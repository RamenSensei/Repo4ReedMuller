import RM.ContactDeriv

/-! Compactness and the two derivative tests at a violating contact. -/
namespace RM.History
open Finset Real Support Signed
open scoped Topology
noncomputable section

namespace Contact

theorem stationary_second {f g : ℝ → ℝ} {p d : ℝ}
    (hm : IsLocalMax f p) (h₁ : ∀ q, HasDerivAt f (g q) q) (h₂ : HasDerivAt g d p) :
    d ≤ 0 := by
  by_contra! h
  have hc := h₂.continuousAt_div
  have hpos := (tendsto_order.mp hc.tendsto).1 0 (by simpa using h)
  have he : ∀ᶠ q in 𝓝 p, f q ≤ f p := hm
  obtain ⟨l,u,hp,hlu⟩ := (he.and hpos).exists_Ioo_subset
  obtain ⟨y,hpy,hyu⟩ := exists_between hp.2
  have hy : f y ≤ f p := (hlu ⟨hp.1.trans hpy,hyu⟩).1
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun q => (h₁ q).continuousAt
  obtain ⟨x,hx,hgx⟩ := exists_hasDerivAt_eq_slope f g hpy hf.continuousOn (fun q _ => h₁ q)
  have h' := (hlu (show x ∈ Set.Ioo l u from ⟨hp.1.trans hx.1,hx.2.trans hyu⟩)).2
  rw [Function.update_of_ne hx.1.ne', hm.hasDerivAt_eq_zero (h₁ p), sub_zero] at h'
  have hgx' : g x ≤ 0 := hgx.trans_le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_nonneg.mpr hpy.le))
  exact (not_lt.mpr
    (div_nonpos_of_nonpos_of_nonneg hgx' (sub_nonneg.mpr hx.1.le))) h'

theorem soft_deriv (v : ℝ) : HasDerivAt soft (Signed.slope v) v :=
  ((Real.hasDerivAt_exp v).const_add 1).log (by positivity)

theorem slope_deriv (v : ℝ) :
    HasDerivAt Signed.slope (Signed.slope v * (1-Signed.slope v)) v := by
  have he := Real.hasDerivAt_exp v
  convert he.div (he.const_add 1) (by positivity) using 1
  all_goals first | rfl | (unfold Signed.slope; field_simp)

theorem psi_deriv (R w p : ℝ) (hw : 0 < w) :
    HasDerivAt (psi R w) (Signed.slope ((p-R)/w)) p := by
  have hd := ((hasDerivAt_id p).sub_const R).div_const w
  convert ((soft_deriv ((p-R)/w)).comp p hd).const_mul w using 1
  all_goals first | rfl | field_simp

theorem slope_comp (R w p : ℝ) :
    let s := Signed.slope ((p-R)/w)
    HasDerivAt (fun q => Signed.slope ((q-R)/w)) (s*(1-s)/w) p := by
  have hd := ((hasDerivAt_id p).sub_const R).div_const w
  convert (slope_deriv ((p-R)/w)).comp p hd using 1
  all_goals first | rfl | ring

theorem initial_lower {m r : ℕ} (a : Plan m r) :
    Real.exp (-(m:ℝ)) ≤ width m r := by
  have hp := rate_mem m r
  have h0 : 0 ≤ balance m r := le_min hp.1 (sub_nonneg.mpr hp.2)
  have h1 : balance m r ≤ 1 := (min_le_left _ _).trans hp.2
  have hd : 0 ≤ depth m r :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos h0 h1)) (Real.log_pos (by norm_num)).le
  have hb : (labelBits m r : ℝ) ≤ m := by exact_mod_cast a.bits
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  rw [width, Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  linarith only [mul_nonneg hlog hd,
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (labelBits m r)),
    hb, Nat.cast_nonneg (α:=ℝ) m]

end Contact


open Contact
variable {m r : ℕ}

theorem Plan.now_width (a : Plan m r) (i : ℕ) :
    (a.now i).width = (a.state i).width := by
  unfold Plan.now
  cases a.rev i <;> rfl

theorem Plan.red_differentiable (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) :
    Differentiable ℝ (a.now i).red := fun q => (a.red_deriv i hi q).differentiableAt

theorem Plan.gap_deriv (a : Plan m r) (i : ℕ) (hi : i ≤ a.h)
    (hw : 0 < (a.state i).width) (p : ℝ) :
    HasDerivAt (a.now i).gap
      (deriv (a.now i).red p - Signed.slope (a.logOdds i p)) p := by
  unfold Profile.gap Plan.logOdds
  rw [a.now_width i]
  exact ((a.red_differentiable i hi p).hasDerivAt).sub
    (psi_deriv (a.now i).rate (a.state i).width p hw)

theorem Plan.gap_curvature (a : Plan m r) (i : ℕ) (hi : i ≤ a.h)
    (hw : 0 < (a.state i).width) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hm : IsLocalMax (a.now i).gap p) :
    let s := Signed.slope (a.logOdds i p)
    0 ≤ deriv (deriv (a.now i).red) p ∧
    deriv (deriv (a.now i).red) p ≤ s * (1-s) / (a.state i).width := by
  refine ⟨?_, ?_⟩
  · rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hp.1 hp.2)]
    exact (a.red_deriv_mono i hi).derivWithin_nonneg
  · apply sub_nonpos.mp
    exact stationary_second hm (a.gap_deriv i hi hw) <|
      ((a.red_twice i hi p).hasDerivAt).sub (slope_comp _ _ _)

theorem Plan.red_tangent (a : Plan m r) (i : ℕ) (hi : i ≤ a.h)
    {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    (a.now i).red p ≤ p * deriv (a.now i).red p := by
  have hd := a.red_differentiable i hi
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (a.now i).red
    (deriv (a.now i).red) hp.1 hd.continuous.continuousOn (fun q _ => (hd q).hasDerivAt)
  rw [a.now_zero i hi, sub_zero, sub_zero] at hx'
  have h := a.red_deriv_mono i hi ⟨hx.1.le, (hx.2.trans hp.2).le⟩
    ⟨hp.1.le,hp.2.le⟩ hx.2.le
  rw [hx', div_le_iff₀ hp.1, mul_comm] at h
  exact h

theorem Plan.gap_lt_red (a : Plan m r) (i : ℕ) (hw : 0 < (a.state i).width) (p : ℝ) :
    (a.now i).gap p < (a.now i).red p := by
  rw [Profile.gap, a.now_width]
  exact sub_lt_self _ (mul_pos hw (soft_pos _))

theorem Plan.contact_interior (a : Plan m r) (i : ℕ) (hi : i ≤ a.h)
    (hw : 0 < (a.state i).width) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hv : width m r < (a.now i).gap p) :
    p ∈ Set.Ioo (0:ℝ) 1 := by
  have h := (width_pos m r).trans hv
  refine ⟨hp.1.lt_of_ne ?_, hp.2.lt_of_ne ?_⟩
  · intro he
    subst p
    have hh := h.trans (a.gap_lt_red i hw 0)
    rw [a.now_zero i hi] at hh
    exact (lt_irrefl _ hh)
  · intro he
    subst p
    rw [Profile.gap, a.now_one i hi, a.now_width, psi_excess hw] at h
    linarith only [h, le_max_left (1-(a.now i).rate) 0,
      mul_pos hw (soft_pos (-|1-(a.now i).rate|/(a.state i).width))]

/-- Quantitative consequences for a violating maximum on the chosen side. -/
structure Plan.Tangency (a : Plan m r) (i : ℕ) (p : ℝ) : Prop where
  interior : p ∈ Set.Ioo (0:ℝ) 1
  derivative : deriv (a.now i).red p = Signed.slope (a.logOdds i p)
  tangent : width m r < p * Signed.slope (a.logOdds i p)
  contact : -(m:ℝ) ≤ a.logOdds i p ∧ a.logOdds i p ≤ 0
  half : Signed.slope (a.logOdds i p) ≤ 1/2
  curvature : let s := Signed.slope (a.logOdds i p)
              0 ≤ deriv (deriv (a.now i).red) p ∧
              deriv (deriv (a.now i).red) p ≤ s*(1-s)/(a.state i).width

theorem Plan.tangency (a : Plan m r) (i : ℕ) (hi : i ≤ a.h)
    (hw : 0 < (a.state i).width) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hm : IsMaxOn (a.now i).gap (Set.Icc (0:ℝ) 1) p) (hr : p ≤ (a.now i).rate)
    (hv : width m r < (a.now i).gap p) : a.Tangency i p := by
  have h := a.contact_interior i hi hw hp hv
  have hx := hm.isLocalMax (Icc_mem_nhds h.1 h.2)
  have he := sub_eq_zero.mp (hx.hasDerivAt_eq_zero (a.gap_deriv i hi hw p))
  have ht := (hv.trans (a.gap_lt_red i hw p)).trans_le (a.red_tangent i hi h)
  rw [he] at ht
  have hs : width m r < Signed.slope (a.logOdds i p) :=
    ht.trans_le (mul_le_of_le_one_left (slope_pos _).le hp.2)
  have hl : -(m:ℝ) ≤ a.logOdds i p := by
    apply Real.exp_le_exp.mp
    refine (initial_lower a).trans (hs.le.trans ?_)
    exact div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hu : a.logOdds i p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hw.le
  refine ⟨h,he,ht,⟨hl,hu⟩,?_,a.gap_curvature i hi hw h hx⟩
  unfold Signed.slope
  rw [div_le_iff₀ (by positivity)]
  linarith only [Real.exp_le_one_iff.mpr hu]

end
end RM.History
