import RM.MarginHazard

/-! Compare the smaller of the two reflected tails before and after the
fiber cutoff. -/
namespace RM.History.Margin
open Finset Real Contact
noncomputable section

def exponent (m r : ℕ) := Overlap.rho (freeBits m r) (cellBits m r)
def tailLoss (m r u t : ℕ) := Overlap.rate (freeBits m r) ((u:ℤ)-t)

theorem tail_anti (m r u : ℕ) : Antitone (tailLoss m r u) :=
  fun _ _ h => Contact.rate_mono _ (sub_le_sub_left (by exact_mod_cast h) _)

theorem reflected (d j : ℕ) (_hj : j < d) :
    Overlap.rate d ((d:ℤ)-1-j) = 1 - rate d j := by
  rw [rate_upper,← Feasible.upper_eq]
  have h : (d:ℝ) - (((d:ℤ)-1-j:ℤ):ℝ) - 1 = j := by push_cast; ring
  rw [h]

namespace Window
variable {m r : ℕ} (h : Window m r)
include h

theorem drop_steps {q : ℕ} (hq : rate m q = balance m r) (hqm : q < m)
    (j k : ℕ) (hj : j+k ≤ q+e m r) :
    rate m j ≤ Real.exp (-(3/10)*ε m r*k) * rate m (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := h.hazard hq hqm hj
    have hu : rate m (j+k) ≤ Real.exp (-(3/10)*ε m r)*rate m (j+(k+1)) := by
      have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(3/10)*ε m r))
        (rate_mem m (j+(k+1))).1
      rw [← Nat.add_assoc,cdf_succ m (j+k)] at ht hh ⊢
      linarith only [ht,hh]
    have hl := ih (by omega)
    rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)

theorem drop_e {q : ℕ} (hq : rate m q = balance m r) (hqm : q < m)
    (j : ℕ) (hj : j ≤ q) :
    rate m j ≤ Real.exp (-(927/1000000)*depth m r) * rate m (j+e m r) := by
  apply le_trans (h.drop_steps hq hqm j _ (Nat.add_le_add_right hj _))
  apply mul_le_mul_of_nonneg_right _ (rate_mem _ _).1
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left h.el h.ep.le,h.ew]

theorem balance_order {q : ℕ} (hq : rate m q = balance m r) (hqm : q < m) :
    (m:ℝ)/2 - 7/10 * W m r ≤ q ∧ (q:ℝ) ≤ (m:ℝ)/2 := by
  have hh := order_lower h.size h.middle hq.ge
  have hu : √((35/100:ℝ)*m*depth m r) ≤ 7/10 * W m r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) h.wp.le,?_⟩
    linarith only [W_sq h.middle,sq_nonneg (W m r)]
  refine ⟨by linarith only [hh,hu],cdf_half hqm ?_⟩
  rw [hq]
  linarith only [show balance m r ≤ rate m r from min_le_left _ _,
    show balance m r ≤ 1-rate m r from min_le_right _ _]

theorem fits {q : ℕ} (hq : rate m q = balance m r) (hqm : q < m) :
    labelBits m r / 2 + e m r ≤ q := by
  have hh' : 2 * ((labelBits m r / 2:ℕ):ℝ) ≤ labelBits m r := by
    exact_mod_cast Nat.mul_div_le (labelBits m r) 2
  exact_mod_cast (show ((labelBits m r / 2:ℕ):ℝ) + (e m r:ℝ) ≤ q by
    linarith only [hh',h.eh,h.wu,h.bu,(h.balance_order hq hqm).1,h.mp])

theorem small_tail {q : ℕ} (hq : rate m q = balance m r) (hqm : q < m)
    {t : ℕ} (ht : Guard.level m r < t) :
    tailLoss m r q t ≤ Real.exp (-(927/1000000)*depth m r)*balance m r := by
  let k := labelBits m r/2
  let j := q-(k+e m r)
  have he : j+(k+e m r) = q := Nat.sub_add_cancel (h.fits hq hqm)
  have he' : (e m r:ℝ) > 0 := by linarith only [h.el,h.wp]
  have he₀ : 0 < e m r := by exact_mod_cast he'
  have hu := (h.balance_order hq hqm).2
  have hu' : 2*q ≤ m := by exact_mod_cast (show 2*(q:ℝ) ≤ m by linarith only [hu])
  have hl : freeBits m r + 2*k = m := h.half_eq
  have hj : 2*j < freeBits m r := by omega
  have hh := shorten_lower (m:=m) (r:=r) j k hj
  rw [hl] at hh
  have hd := h.drop_e hq hqm (j+k) (by omega)
  rw [Nat.add_assoc,he,hq] at hd
  apply le_trans (tail_anti m r q (h.shift ht))
  change Overlap.rate (freeBits m r) ((q:ℤ)-((k+e m r:ℕ):ℤ)) ≤ _
  rw [show (q:ℤ)-((k+e m r:ℕ):ℤ) = (j:ℤ) by omega,Overlap.code_rate]
  exact hh.trans hd

theorem large_tail {q : ℕ} (hq : rate m q = balance m r) (hqm : q < m)
    {t : ℕ} (ht : Guard.level m r < t) :
    balance m r ≤ Real.exp (-(737/1000000)*depth m r)*(1-tailLoss m r (m-1-q) t) := by
  let k := labelBits m r/2
  let j := q-k+e m r
  have hf : k+e m r ≤ q := h.fits hq hqm
  have hl : freeBits m r + 2*k = m := h.half_eq
  have hj : j+k = q+e m r := by omega
  have hj' : (j:ℝ)+(k:ℝ) = q+(e m r:ℝ) := by exact_mod_cast hj
  have hl' : (freeBits m r:ℝ) + 2*k = m := by exact_mod_cast hl
  obtain ⟨h₀,h₁⟩ := h.balance_order hq hqm
  have hh : (freeBits m r:ℝ)/2 - 7/10*W m r ≤ j := by
    linarith only [hj',hl',h₀,Nat.cast_nonneg (α:=ℝ) (e m r)]
  have hjd : j < freeBits m r := by
    exact_mod_cast (show (j:ℝ) < freeBits m r by
      linarith only [h₁,hj',hl',h.eh,h.wu,h.dl,h.mp])
  have hx : tailLoss m r (m-1-q) (k+e m r) = 1-rate (freeBits m r) j := by
    rw [tailLoss,← reflected _ _ hjd]
    congr 1
    omega
  have hs := h.shorten_upper j k hh
  rw [hl,hj] at hs
  have hd := h.drop_e hq hqm q le_rfl
  rw [hq] at hd
  apply le_trans (hd.trans (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le))
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul _ _ (rate_mem _ _).1 (Real.exp_pos _).le
  · apply Real.exp_le_exp.mpr
    unfold k
    linarith only [h.length_exponent]
  · have hh' := tail_anti m r (m-1-q) (h.shift ht)
    rw [hx] at hh'
    linarith only [hh']

end Window
end
end RM.History.Margin
