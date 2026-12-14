import RM.CutInvariant

/-! A lower bound on the central atom relative to the smaller of the
two cumulative probabilities in the next dimension. -/
namespace RM.Cut
open Finset
noncomputable section

variable {d r : ℕ}

theorem one_step (d : ℕ) (j : ℤ) :
    Overlap.rate (d+1) j = (Overlap.rate d j + Overlap.rate d (j-1))/2 := by
  have he : Overlap.shift (Overlap.ball j) = Overlap.ball (j-1) := by
    funext k
    unfold Overlap.shift Overlap.ball
    simp only [show (((k+1:ℕ):ℤ) ≤ j) ↔ ((k:ℤ) ≤ j-1) by omega]
  rw [Overlap.rate,Overlap.avg,he]
  unfold Overlap.rate
  ring

theorem cast_rate (d r : ℕ) : Overlap.rate d r = rate d r := Overlap.code_rate _ _

theorem atom_diff (d r : ℕ) :
    Overlap.rate d r - Overlap.rate d ((r:ℤ)-1) = (d.choose r : ℝ) / N d := by
  cases r with
  | zero =>
    have he : Overlap.ball (-1) = fun _ => 0 := by
      funext i
      exact if_neg (by omega)
    rw [Overlap.code_rate,dim_formula, Nat.cast_zero,zero_sub,Overlap.rate,he,Overlap.avg_const]
    simp
  | succ r =>
    rw [show ((r+1:ℕ):ℤ)-1 = (r:ℤ) by omega,Overlap.code_rate,Overlap.code_rate,
      dim_formula,dim_formula,sum_range_succ,Nat.cast_add]
    ring

theorem choose_mono {k r d : ℕ} (h : k ≤ r) (hr : r ≤ d/2) : d.choose k ≤ d.choose r := by
  induction r, h using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem atom_left (hr : r ≤ d/2) :
    rate d r ≤ (d+1:ℝ) * ((d.choose r:ℝ) / N d) := by
  rw [rate,dim_formula,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (N_pos_cast _).le
  have h : (∑ k ∈ range (r+1), d.choose k) ≤ (d+1)*d.choose r := by
    calc
      _ ≤ ∑ _ ∈ range (r+1), d.choose r :=
        sum_le_sum fun _ hk => choose_mono (Nat.le_of_lt_succ (mem_range.mp hk)) hr
      _ = (r+1)*d.choose r := by rw [sum_const,card_range,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast h

theorem atom_bound (hr : r ≤ d) :
    balance (d+1) r ≤ (d+1:ℝ) * (Overlap.rate d r - Overlap.rate d ((r:ℤ)-1)) := by
  have he := one_step d r
  rw [cast_rate] at he
  have hc : 0 ≤ Overlap.rate d r - Overlap.rate d ((r:ℤ)-1) := by rw [atom_diff]; positivity
  rw [atom_diff]
  by_cases h : r ≤ d/2
  · have hh := atom_left h
    rw [← cast_rate] at hh
    exact (min_le_left _ _).trans (by linarith only [he,hc,hh])
  · have h' : d-r ≤ d/2 := by omega
    have hh := atom_left h'
    rw [Nat.choose_symm hr] at hh
    have ht : rate d (d-r) = 1 - Overlap.rate d ((r:ℤ)-1) := by
      have hd := dual_rate (m:=d) (r:=r-1) (by omega)
      rw [show d-1-(r-1) = d-r by omega,← cast_rate d (r-1),
        show ((r-1:ℕ):ℤ) = (r:ℤ)-1 by omega] at hd
      exact hd
    rw [ht] at hh
    exact (min_le_right _ _).trans (by linarith only [he,hc,hh])

end
end RM.Cut
