import RM.MarginAtoms

/-! Quantitative control of length changes. At each step two observations
are added and the threshold moves by one. -/
namespace RM.History.Margin
open Finset Real Contact
noncomputable section

variable {m r : ℕ}

theorem stretch (n j : ℕ) (hj : j ≤ n) (h : 2*(j:ℝ) < n) :
    rate n j ≤ rate (n+2) (j+1) := by
  rw [cdf_change]
  apply le_add_of_nonneg_right
  apply div_nonneg _ (by norm_num)
  apply sub_nonneg.mpr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < j+1 by positivity)
  rw [atom_ratio hj]
  apply mul_le_mul_of_nonneg_left _ (atom_nonneg _ _)
  have hc : 2*j < n := by exact_mod_cast h
  have hc' : j+1 ≤ n-j := by omega
  have hl : (j:ℝ)+1 ≤ ((n-j:ℕ):ℝ) := by exact_mod_cast hc'
  rwa [Nat.cast_sub hj] at hl

namespace Window
variable (h : Window m r)
include h

theorem atom_advance {n j : ℕ} (hn : 999/1000 * (m:ℝ) ≤ n)
    (hj : (n:ℝ)/2 - W m r ≤ j) :
    atom n (j+1) ≤ (1+5*ε m r)*atom n j := by
  by_cases hjn : j ≤ n
  · have hl : 49/100 * (m:ℝ) ≤ j := by linarith only [hn,hj,h.wu,h.mp]
    have hu := mul_le_mul_of_nonneg_left hl h.ep.le
    have hr : (n:ℝ)-j ≤ (1+5*ε m r)*(j+1) := by
      linarith only [hu,h.em,h.ep,hj,h.wp]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < j+1 by positivity)
    rw [atom_ratio hjn,mul_right_comm (1+5*ε m r),mul_comm _ (atom n j)]
    exact mul_le_mul_of_nonneg_left hr (atom_nonneg _ _)
  · have he : atom n (j+1) = 0 := by
      simp only [atom,Nat.choose_eq_zero_of_lt (by omega : n < j+1),Nat.cast_zero,zero_div]
    rw [he]
    exact mul_nonneg (by have := h.ep; positivity) (atom_nonneg _ _)

theorem cdf_block (n j k : ℕ) (hn : 999/1000 * (m:ℝ) ≤ n)
    (hj : (n:ℝ)/2-W m r + k ≤ j) (hk : k*ε m r ≤ 1/5) :
    ((k:ℝ)+1)/2 * atom n j ≤ rate n j := by
  induction k generalizing j with
  | zero =>
    have hh : atom n j ≤ rate n j := by
      rw [cdf_sum]
      exact single_le_sum (f:=atom n) (fun i _ => atom_nonneg n i) (mem_range.mpr (by omega))
    rw [Nat.cast_zero]
    linarith only [hh,atom_nonneg n j]
  | succ k ih =>
    cases j with
    | zero =>
      rw [Nat.cast_zero,Nat.cast_succ] at hj
      linarith only [hj,h.wu,h.mp,hn,Nat.cast_nonneg (α:=ℝ) k]
    | succ j =>
      rw [Nat.cast_succ,Nat.cast_succ] at hj
      rw [Nat.cast_succ] at hk ⊢
      have ih' := ih j (by linarith only [hj]) (by linarith only [hk,h.ep])
      have hq := h.atom_advance hn
        (show (n:ℝ)/2-W m r ≤ j by linarith only [hj,Nat.cast_nonneg (α:=ℝ) k])
      have hz := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) k)
      have hr := mul_le_mul_of_nonneg_right hk (atom_nonneg n j)
      rw [cdf_succ]
      linarith only [ih',hz,hr,mul_nonneg h.ep.le (atom_nonneg n j)]

theorem hazard_upper {n j : ℕ} (hn : 999/1000 * (m:ℝ) ≤ n)
    (hj : (n:ℝ)/2 - 7/10*W m r ≤ j) :
    atom n j ≤ 10*ε m r * rate n j := by
  let k := ⌊(1/5:ℝ)/ε m r⌋₊
  have hk : (k:ℝ)*ε m r ≤ 1/5 :=
    (le_div_iff₀ h.ep).mp (Nat.floor_le (by have := h.ep; positivity))
  have hk' : 1/5 ≤ ((k:ℝ)+1)*ε m r :=
    ((div_lt_iff₀ h.ep).mp (Nat.lt_floor_add_one _)).le
  have hl : (k:ℝ) ≤ 1/5*W m r := by
    apply le_of_mul_le_mul_right _ h.ep
    linarith only [hk,h.ew,depth_one h.middle]
  have hh := h.cdf_block n j k hn (by linarith only [hj,hl,h.wp]) hk
  linarith only [mul_le_mul_of_nonneg_right hk' (atom_nonneg n j),
    mul_le_mul_of_nonneg_left hh h.ep.le]

theorem single_length {n j : ℕ} (hn : 999/1000 * (m:ℝ) ≤ n)
    (hj : (n:ℝ)/2 - 7/10*W m r ≤ j) :
    rate (n+2) (j+1) ≤ Real.exp (13*(ε m r)^2) * rate n j := by
  have h₀ := h.atom_advance hn (show (n:ℝ)/2-W m r ≤ j by linarith only [hj,h.wp])
  have h₁ := h.hazard_upper hn hj
  rw [cdf_change]
  linarith only [h₀,mul_le_mul_of_nonneg_left h₁ h.ep.le,
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (13*(ε m r)^2)) (rate_mem n j).1,
    mul_nonneg (sq_nonneg (ε m r)) (rate_mem n j).1]


omit h in
theorem shorten_lower (j k : ℕ) (hj : 2*j < freeBits m r) :
    rate (freeBits m r) j ≤ rate (freeBits m r + 2*k) (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (stretch _ _ (by omega)
      (by exact_mod_cast (show 2*(j+k) < freeBits m r+2*k by omega)))

theorem shorten_upper (j k : ℕ)
    (hj : (freeBits m r:ℝ)/2 - 7/10*W m r ≤ j) :
    rate (freeBits m r + 2*k) (j+k) ≤
      Real.exp (k*(13*(ε m r)^2)) * rate (freeBits m r) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul,Real.exp_add]
    have hn : 999/1000 * (m:ℝ) ≤ ((freeBits m r + 2*k:ℕ):ℝ) :=
      h.dl.trans (by exact_mod_cast (Nat.le_add_right (freeBits m r) (2*k)))
    have hh : ((freeBits m r+2*k:ℕ):ℝ)/2 - 7/10*W m r ≤ ((j+k:ℕ):ℝ) := by
      push_cast
      linarith only [hj]
    apply le_trans (h.single_length hn hh)
    exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq (by ring)

theorem half_eq : freeBits m r + 2*(labelBits m r/2) = m := by
  have hh := h.len
  unfold labelBits at hh ⊢
  omega

theorem length_exponent :
    ((labelBits m r/2:ℕ):ℝ) * (13*(ε m r)^2) ≤ 19/100000*depth m r := by
  have hh : 2 * ((labelBits m r/2:ℕ):ℝ) ≤ 29/1000000*m := by
    exact le_trans (show 2 * ((labelBits m r/2:ℕ):ℝ) ≤ labelBits m r by
      exact_mod_cast Nat.mul_div_le (labelBits m r) 2) h.bu
  have he : (m:ℝ) * (ε m r)^2 = depth m r := by
    rw [sq,← mul_assoc,mul_comm (m:ℝ),h.em,mul_comm,h.ew]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (ε m r)),he,depth_one h.middle]

end Window
end
end RM.History.Margin
