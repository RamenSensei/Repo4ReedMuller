import RM.ContactGrowth
import RM.Feasible

/-! A lower estimate for the binomial tail obtained by shifting atoms in
an interval ending at the center. All shifts use integer orders. -/
namespace RM.History.Contact
open Finset Real Feasible Overlap
noncomputable section

theorem upper_reflect (d : ℕ) (z : ℝ) :
    upper d z = avg (1/2) d (fun i => cut z (d-i)) := by
  let S := (univ : Finset (Fin d))
  have hs : S.card = d := by simp [S]
  have h (f : ℕ → ℝ) : avg (1/2) d f = (∑ T ∈ S.powerset, f T.card) / 2^d := by
    simpa only [hs] using fair_powerset S f
  rw [upper,h,h]
  congr 1
  refine sum_bij' (fun T _ => S \ T) (fun T _ => S \ T)
    (fun T _ => mem_powerset.mpr sdiff_subset) (fun T _ => mem_powerset.mpr sdiff_subset)
    (fun T ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht))
    (fun T ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)) ?_
  intro T ht
  have hc := card_le_card (mem_powerset.mp ht)
  rw [hs] at hc
  rw [card_sdiff_of_subset (mem_powerset.mp ht),hs,Nat.sub_sub_self hc]

theorem rate_upper (d : ℕ) (t : ℤ) :
    Overlap.rate d t = upper d ((d:ℝ)-t-1) := by
  rw [upper_reflect]
  apply avg_agree
  intro i hi
  unfold cut ball
  have h : (d:ℝ)-t-1 < ((d-i:ℕ):ℝ) ↔ (i:ℤ) ≤ t := by
    rw [Nat.cast_sub hi]
    have he : (d:ℝ)-t-1 < (d:ℝ)-i ↔ (i:ℝ) < t+1 := by constructor <;> intro hh <;> linarith
    rw [he]
    exact_mod_cast (show (i:ℤ) < t+1 ↔ (i:ℤ) ≤ t by omega)
  simp only [h]

theorem center (d : ℕ) : upper d ((d:ℝ)/2) ≤ 1/2 := by
  have he : upper d ((d:ℝ)/2) + upper d ((d:ℝ)/2) ≤ 1 := by
    conv_lhs => rhs; rw [upper_reflect]
    rw [upper, ← avg_sum]
    conv_rhs => rw [← avg_const (1/2) 1 d]
    apply avg_mono (by norm_num) (by norm_num)
    intro i hi
    unfold cut
    rw [Nat.cast_sub hi]
    split_ifs <;> linarith
  linarith

theorem central_mass (d : ℕ) (hd : 0 < (d:ℝ)) :
    1/4 ≤ upper d ((d:ℝ)/2-√d) - upper d ((d:ℝ)/2) := by
  let z := (d:ℝ)/2-√d
  have hp : 0 < √(d:ℝ) := Real.sqrt_pos.mpr hd
  have hh' : 1 - upper d z ≤ Real.exp (-2) := by
    have hc : 1 - upper d z ≤ avg (1/2) d
        (fun i => Real.exp ((-(2/√d))*(2*(i:ℝ)-2*z))) := by
      conv_lhs => lhs; rw [← avg_const (1/2) 1 d]
      rw [upper,← avg_sub]
      apply avg_mono (by norm_num) (by norm_num)
      intro i _
      unfold cut
      split
      · rw [sub_self]
        exact (Real.exp_pos _).le
      next h =>
        rw [sub_zero, Real.one_le_exp_iff]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (by linarith only [h])
    rw [mgf] at hc
    apply hc.trans
    have hb := pow_le_pow_left₀ (Real.cosh_pos (-(2/√d))).le
      (Real.cosh_le_exp_half_sq (-(2/√d))) d
    rw [← Real.exp_nat_mul] at hb
    apply le_trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold z
    field_simp
    nlinarith only [Real.sq_sqrt hd.le]
  have ha : Real.exp (-2) ≤ 1/4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.add_one_le_exp 1]
  linarith only [center d,hh',ha]


private theorem atom (d i t : ℕ) (hd : 0 < (d:ℝ))
    (hi : (i:ℝ) ≤ (d:ℝ)/2+t) (ht : (t:ℝ) ≤ (d:ℝ)/40) :
    Real.exp (-(17/4)*((t:ℝ)+1)/d) * (d.choose i:ℝ) ≤ d.choose (i+1) := by
  have hle : i ≤ d := by
    exact_mod_cast (show (i:ℝ) ≤ d by linarith only [hi,ht,hd])
  have he : (d.choose (i+1):ℝ)*((i+1:ℕ):ℝ) = (d.choose i:ℝ)*((d-i:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq d i
  rw [Nat.cast_sub hle,Nat.cast_succ] at he
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < i+1 by positivity)
  rw [he,mul_comm (Real.exp _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [neg_mul,neg_div,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  have hh : (i:ℝ)+1 ≤ ((17/4)*((t:ℝ)+1)/d+1)*(d-i) := by
    have hu : (19/40:ℝ)*d ≤ d-i := by linarith only [hi,ht]
    rw [add_mul,one_mul]
    have hm := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ (17/4)*((t:ℝ)+1)/d by positivity)
    rw [show (17/4)*((t:ℝ)+1)/d*(19/40*d)=323/160*((t:ℝ)+1) by field_simp; ring] at hm
    linarith only [hm,hi,Nat.cast_nonneg (α:=ℝ) t]
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
    (sub_nonneg.mpr (by exact_mod_cast hle)))

theorem atom_shift_lower (d i t : ℕ) (hd : 0 < (d:ℝ))
    (hi : (i:ℝ) ≤ (d:ℝ)/2) (ht : (t:ℝ) ≤ (d:ℝ)/40) :
    Real.exp (-(17/8)*(t:ℝ)*(t+1)/d) * (d.choose i:ℝ) ≤ d.choose (i+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ] at ht ⊢
    have hl : (t:ℝ) ≤ (d:ℝ)/40 := by linarith only [ht]
    have h := atom d (i+t) t hd (by push_cast; linarith only [hi]) hl
    have he : -(17/8:ℝ)*((t:ℝ)+1)*(t+1+1)/d =
        -(17/4:ℝ)*(t+1)/d + -(17/8:ℝ)*t*(t+1)/d := by ring
    rw [he, Real.exp_add, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hl) (Real.exp_pos _).le).trans h

theorem shift_lower (d t : ℕ) (hd : 0 < (d:ℝ)) (ht : (t:ℝ) ≤ (d:ℝ)/40)
    {z : ℝ} (hz : z ≤ d/2-√(d:ℝ)+t) :
    Real.exp (-(17/8)*(t:ℝ)*(t+1)/d) * (1/4) ≤ upper d z := by
  let A (y : ℝ) := (range (d+1)).filter (fun j : ℕ => y < (j:ℝ))
  let S := A (d/2-√(d:ℝ)) \ A (d/2)
  let f (i : ℕ) := (d.choose i:ℝ)
  let g (i : ℕ) := i+t
  let β := Real.exp (-(17/8)*(t:ℝ)*(t+1)/d)
  have hh (i : ℕ) (hi : i ∈ S) : (i:ℝ) ≤ (d:ℝ)/2 := by
    obtain ⟨hl,hu⟩ := mem_sdiff.mp hi
    exact le_of_not_gt (fun h => hu (mem_filter.mpr ⟨(mem_filter.mp hl).1,h⟩))
  have sub : S.image g ⊆ A z := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have h₁ := (mem_filter.mp (mem_sdiff.mp hi).1).2
    have h₂ : g i ≤ d := by
      have h : (g i:ℝ) ≤ d := by
        unfold g
        push_cast
        linarith only [hh i hi,ht,hd]
      exact_mod_cast h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₂), by
      unfold g; push_cast; linarith only [h₁,hz]⟩
  have hl : (∑ i ∈ A (d/2-√(d:ℝ)), f i) - (∑ i ∈ A (d/2), f i) ≤ ∑ i ∈ S, f i := by
    rw [sub_le_iff_le_add, ← sum_union (show Disjoint S (A (d/2)) from sdiff_disjoint)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => by
        by_cases h : i ∈ A (d/2)
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
      (fun i _ _ => Nat.cast_nonneg _)
  have hr : β * (∑ i ∈ S, f i) ≤ ∑ i ∈ A z, f i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.cast_nonneg _))
    rw [sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h : Set.InjOn g ↑S),mul_sum]
    exact sum_le_sum (fun i hi => atom_shift_lower d i t hd (hh i hi) ht)
  apply le_trans (mul_le_mul_of_nonneg_left (central_mass d hd) (Real.exp_pos _).le)
  rw [upper_sum,upper_sum,upper_sum,← sub_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans hr) (by positivity)

end
end RM.History.Contact
