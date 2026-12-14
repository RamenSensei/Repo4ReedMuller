import RM.Iso
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Integration with a one-sided logarithmic profile. -/
namespace RM.Iso
open Real Pivotal Support Finset Set
noncomputable section

private theorem root_lower {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    5/4 ≤ √(1 - log x) := by
  have hs : √x ≤ 23 / 32 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hx']⟩
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at hl
  apply Real.le_sqrt_of_sq_le
  linarith only [hl, hs]

private theorem speed {x t s : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) (hs : 0 < s)
    (ht : x * (√(1 - log x) - 1) ≤ -4 / s * t) :
    s/40 ≤ -(t/x)/(2 * √(1 - log x)) := by
  have hu := root_lower hx hx'
  have hu' : 0 < 2 * √(1 - log x) := by linarith only [hu]
  rw [le_div_iff₀ hu', ← neg_div, le_div_iff₀ hx]
  rw [div_mul_eq_mul_div] at ht
  have h := (le_div_iff₀ hs).mp ht
  linarith only [h, mul_le_mul_of_nonneg_left hu (mul_pos hs hx).le]

private theorem root_hasDerivAt {g : ℝ → ℝ} {a : ℝ} (hd : DifferentiableAt ℝ g a)
    (ha : 0 < g a) (ha' : g a ≤ 1/2) :
    HasDerivAt (fun x => √(1 - log (g x)))
      (-(deriv g a / g a) / (2 * √(1 - log (g a)))) a := by
  have hh := (hd.hasDerivAt.log ha.ne').const_sub 1
  have hz : 0 < 1 - log (g a) := by
    linarith [Real.log_nonpos ha.le (show g a ≤ 1 by linarith only [ha'])]
  have he : HasDerivAt (fun x : ℝ => x^2) (2 * √(1 - log (g a))) (√(1 - log (g a))) := by
    simpa using hasDerivAt_pow 2 (√(1 - log (g a)))
  apply HasDerivAt.of_comp_left hh.continuousAt.sqrt he hh (by positivity)
  have hevent := hh.continuousAt.eventually (lt_mem_nhds hz)
  exact hevent.mono (fun x hx => Real.sq_sqrt hx.le)

variable {E : Type} [Fintype E]

theorem iid_continuous (f : Finset E → ℝ) : Continuous (fun p => iid p f) := by
  unfold iid mass
  refine continuous_finsetSum _ (fun O _ => ?_)
  exact ((continuous_id.pow O.card).mul
    ((continuous_const.sub continuous_id).pow (Fintype.card E - O.card))).mul continuous_const

variable [DecidableEq E]

theorem iid_decreases {A : Finset E → Prop} (ha : Antitone A)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    iid q (indicatorOf A) ≤ iid p (indicatorOf A) := by
  have hf := ind_anti (A := A) (fun _ _ h => ha h)
  simpa only [avg, Finset.powerset_univ, card_univ, iid, mass] using avg_anti univ hp hpq hq hf

/-- The transformation is used only when the final event probability is
positive. Monotonicity then keeps its logarithm defined on the whole interval.
The derivative inequality is needed only in the open interval. -/
theorem integrated (hI : Profile (fun x => x * (√(1 - Real.log x) - 1))) :
    RM.Threshold := by
  intro F instF instD A ha L hL hpiv p v hp hv hpv hhalf
  let g := fun u => iid u (indicatorOf A)
  change g p ≤ 1/2 at hhalf
  change g (p+v) ≤ _
  rcases hv.eq_or_lt with he | hv'
  · rw [← he, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, Real.exp_zero]
    linarith only [hhalf]
  by_cases hend : 0 < g (p+v)
  case neg => exact (le_of_not_gt hend).trans (Real.exp_pos _).le
  have hr (q : ℝ) (hq : q ∈ Icc p (p+v)) : 0 < g q ∧ g q ≤ 1/2 := by
    exact ⟨hend.trans_le (iid_decreases ha (hp.trans hq.1) hq.2 hpv),
      (iid_decreases ha hp hq.1 (hq.2.trans hpv)).trans hhalf⟩
  let H := fun q => √(1 - log (g q))
  let D := fun q => -(deriv g q / g q) / (2 * H q)
  have hc : ContinuousOn H (Icc p (p+v)) := by
    have hg : Continuous g := iid_continuous (indicatorOf A)
    have hl := hg.continuousOn.log (s := Icc p (p+v)) (fun q hq => (hr q hq).1.ne')
    exact (continuousOn_const.sub hl).sqrt
  have hd (q : ℝ) (hq : q ∈ Ioo p (p+v)) : HasDerivAt H (D q) q := by
    have hgd : DifferentiableAt ℝ g q :=
      (iid_derivative q (hq.2.trans_le hpv) (indicatorOf A)).differentiableAt
    have hh := hr q (Ioo_subset_Icc_self hq)
    exact root_hasDerivAt hgd hh.1 hh.2
  obtain ⟨q,hq,hde⟩ := exists_hasDerivAt_eq_slope H D (lt_add_of_pos_right p hv') hc hd
  have hdf := differential hI A ha L hL hpiv q (hp.trans_lt hq.1) (hq.2.trans_le hpv)
  obtain ⟨hpos,hsmall⟩ := hr q (Ioo_subset_Icc_self hq)
  have hspeed : √(L:ℝ)/40 ≤ D q := speed hpos hsmall (by positivity) hdf
  rw [hde, add_sub_cancel_left] at hspeed
  have hdif := (le_div_iff₀ hv').mp hspeed
  obtain ⟨hp0,hph⟩ := hr p ⟨le_rfl, le_add_of_nonneg_right hv⟩
  have hstart : 5/4 ≤ H p := root_lower hp0 hph
  have hsum : 1 + √(L:ℝ)/40*v ≤ H (p+v) := by linarith only [hstart, hdif]
  have hsq := pow_le_pow_left₀ (by positivity) hsum 2
  have htop : H (p+v)^2 = 1 - log (g (p+v)) := by
    apply Real.sq_sqrt
    have hu := (hr (p+v) ⟨le_add_of_nonneg_right hv,le_rfl⟩).2
    linarith [Real.log_nonpos hend.le (show g (p+v) ≤ 1 by linarith only [hu])]
  apply (Real.log_le_iff_le_exp hend).mp
  have hx : (√(L:ℝ)/40*v)^2 = (L:ℝ) * v^2 / 1600 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  linarith only [hsq, htop, hx, mul_nonneg (Real.sqrt_nonneg (L:ℝ)) hv]

end
end RM.Iso

