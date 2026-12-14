import RM.SmallSplit
import RM.Feasible
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
For a positive tilt s, a shortened Reed--Muller dimension is bounded
by exp(s(j-b)) times a power of its support size. This normalization
absorbs the factor from the binomial generating function.
-/
namespace RM.Small
open Finset Real
noncomputable section

def exponent (s : ℝ) := log (1+exp s) / log 2

theorem exp_ge_one {s : ℝ} (hs : 0 ≤ s) : 1 ≤ exponent s := by
  have he : 2 ≤ 1 + exp s := by linarith only [Real.one_le_exp_iff.mpr hs]
  apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
  rw [one_mul]
  exact log_le_log (by norm_num) he

theorem twoPow (s : ℝ) : (2:ℝ)^exponent s = 1+exp s := by
  rw [exponent,Real.rpow_def_of_pos (by norm_num),
    mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne',exp_log (by positivity)]

private theorem convex_step {x y v : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hv : 1 ≤ v) :
    (x+x)^v - x^v ≤ (x+y)^v - y^v := by
  rcases hxy.eq_or_lt with rfl | hxy'
  · exact le_rfl
  let f := fun z : ℝ => (x+z)^v - z^v
  let g := fun z : ℝ => v * (x+z)^(v-1) - v * z^(v-1)
  have hd (z : ℝ) : HasDerivAt f (g z) z := by
    have hg := ((hasDerivAt_id z).const_add x).rpow_const (Or.inr hv)
    have hh := hg.sub (Real.hasDerivAt_rpow_const (x:=z) (Or.inr hv))
    simp only [one_mul,id_eq] at hh
    exact hh
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hxy' hc.continuousOn (fun z _ => hd z)
  have hgz : 0 ≤ g z := by
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hv)
    exact Real.rpow_le_rpow (hx.trans hz.1.le) (le_add_of_nonneg_left hx) (sub_nonneg.mpr hv)
  rw [he,le_div_iff₀ (sub_pos.mpr hxy'),zero_mul] at hgz
  exact sub_nonneg.mp hgz

theorem combine {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y^exponent s + exp s * x^exponent s ≤ (x+y)^exponent s := by
  have h := convex_step hx hxy (exp_ge_one hs)
  rw [← two_mul,Real.mul_rpow (by norm_num) hx,twoPow] at h
  linarith only [h]

private theorem zero_step (j : ℕ) {s : ℝ} (hs : 0 ≤ s) (S : Finset (Point 0)) :
    (defect j Sᶜ:ℝ) ≤ exp (s*(j-((0:ℕ):ℝ))) * (S.card:ℝ)^exponent s := by
  have h := (defect_bounds j Sᶜ).2
  rw [card_compl,card_point,Nat.sub_sub_self (by rw [← card_point]; exact card_le_univ S)] at h
  apply (Nat.cast_le (α:=ℝ)).mpr h |>.trans
  have he := exp_ge_one hs
  have h1 : (S.card:ℝ) ≤ (S.card:ℝ)^exponent s := by
    rcases Nat.eq_zero_or_pos S.card with hh|hh
    · rw [hh,Nat.cast_zero]
      exact Real.rpow_nonneg le_rfl _
    · have hcard : (1:ℝ) ≤ S.card := by exact_mod_cast hh
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hcard he
  exact h1.trans (le_mul_of_one_le_left (by positivity)
    (Real.one_le_exp_iff.mpr (by rw [Nat.cast_zero,sub_zero]; positivity)))

theorem dimension_bound {s : ℝ} (hs : 0 ≤ s) (b j : ℕ) (S : Finset (Point b)) :
    (defect j Sᶜ:ℝ) ≤ exp (s*((j:ℝ)-b)) * (S.card:ℝ)^exponent s := by
  induction b generalizing j with
  | zero => exact zero_step j hs S
  | succ b ih =>
    let U := side S ∅ ∪ side S univ
    let T := side S ∅ ∩ side S univ
    have hc : (T.card:ℝ) + U.card = S.card := by
      exact_mod_cast (show T.card + U.card = S.card by
        rw [add_comm,card_union_add_card_inter,side_card])
    have htu : T ⊆ U := inter_subset_left.trans subset_union_left
    have hx := combine hs (Nat.cast_nonneg (α:=ℝ) T.card)
      (Nat.cast_le.mpr (card_le_card htu))
    rw [hc] at hx
    let c := exp (s*((j:ℝ)-↑(b+1:ℕ)))
    have hu : ((if j = 0 then 0 else defect (j-1) Uᶜ : ℕ):ℝ) ≤ c * (U.card:ℝ)^exponent s := by
      split
      · rw [Nat.cast_zero]
        unfold c
        positivity
      next h =>
        have he : c = exp (s*(((j-1:ℕ):ℝ)-b)) := by
          unfold c
          rw [Nat.cast_succ,Nat.cast_sub (by omega),Nat.cast_one]
          congr 1
          ring
        rw [he]
        exact ih (j-1) U
    have ht : (defect j Tᶜ:ℝ) ≤ c * (exp s * (T.card:ℝ)^exponent s) := by
      rw [← mul_assoc,show c * exp s = exp (s*((j:ℝ)-b)) by
        unfold c
        rw [← exp_add,Nat.cast_succ]
        congr 1
        ring]
      exact ih j T
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (split j S)
    rw [Nat.cast_add] at hh
    apply (hh.trans (add_le_add hu ht)).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hx (exp_pos _).le

end
end RM.Small

