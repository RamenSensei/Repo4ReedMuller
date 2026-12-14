import RM.Scaling
import RM.Terminal

namespace RM
open Real Filter
noncomputable section

/-- At fixed m this expresses the event of failure for a specified erasure
probability. The product measure is on the surviving coordinates. -/
def bec (m r : ℕ) (η : ℝ) := iid (1-η) (fail m r)

theorem conjecture14 (h : UniformScaling) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, ∀ e η : ℝ,
      rate m r ≤ 1 - e → 0 ≤ η → η < e - (N m:ℝ)^(-(1/50000:ℝ)) →
      bec m r η ≤ errorBound m := by
  obtain ⟨m₀,hm⟩ := h 1 zero_lt_one
  refine ⟨m₀,fun m h₁ r hr e η he hη hg => (hm m h₁ r hr).2.2.1 (1-η) ?_ ?_⟩
  · unfold gapSize
    linarith
  · linarith

theorem conjecture16 (h : UniformScaling) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, ∀ e η : ℝ,
      rate m r ≤ 1 - e → (N m:ℝ)^(-(1/50000:ℝ)) < e → e < 1/2 →
      0 ≤ η → η < e^2 → bec m r η ≤ errorBound m := by
  obtain ⟨m₀,hm⟩ := h (1/2) (by norm_num)
  refine ⟨m₀,fun m h₁ r hr e η he hl hu hη hg => (hm m h₁ r hr).2.2.1 (1-η) ?_ ?_⟩
  · have hp := (rpow_pos_of_pos (N_pos_cast m) _).trans hl
    unfold gapSize
    linarith only [he,hl,hg,mul_lt_mul_of_pos_left hu hp]
  · linarith

theorem remark15 (h : UniformScaling) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m,
      let k := K m r + ⌈(N m:ℝ)^(1 - 1/50000:ℝ)⌉₊
      k ≤ N m →
      fixed k (indicatorOf (fun O : Finset (Point m) =>
        ∃ a : Message m r, a ≠ 0 ∧ ∀ x ∈ O, eval a x = 0)) ≤ errorBound m := by
  obtain ⟨m₀,hm⟩ := h 1 zero_lt_one
  refine ⟨m₀,fun m h₁ r hr => ?_⟩
  intro k hk
  have he : (fun O : Finset (Point m) =>
      ∃ a : Message m r, a ≠ 0 ∧ ∀ x ∈ O, eval a x = 0) = bad m r :=
    funext fun O => propext (ambiguity r O).symm
  rw [he]
  refine (hm m h₁ r hr).2.2.2 k ?_ hk
  unfold k gapSize
  rw [one_mul,sub_eq_add_neg,Real.rpow_add (N_pos_cast m),Real.rpow_one]

theorem limit_error : Tendsto errorBound atTop (nhds 0) := by
  have hh : Tendsto (fun m : ℕ => ((2:ℝ)^(4973/10000:ℝ))^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) (by norm_num))
  have he : errorBound = (fun m : ℕ => exp (-(((2:ℝ)^(4973/10000:ℝ))^m))) := by
    funext m
    unfold errorBound N
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num), mul_comm,
      Real.rpow_mul_natCast (by norm_num)]
  rw [he]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)

theorem conditional_three (h : ThreePointComparison) : UniformScaling :=
  conditional_scaling (comparison_of_three h)

end
end RM
