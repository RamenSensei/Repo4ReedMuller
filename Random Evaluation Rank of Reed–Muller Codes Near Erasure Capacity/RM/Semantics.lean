import RM.Consequences
namespace RM
open Finset Real Pivotal
noncomputable section

/-- Bernoulli channel written directly on erasure patterns. -/
theorem erasures (m r : ℕ) (η : ℝ) :
    bec m r η = ∑ S : Finset (Point m), η^S.card * (1-η)^(N m-S.card) *
      indicatorOf (fun O => ∃ a : Message m r, a ≠ 0 ∧ ∀ x ∈ O, eval a x = 0) Sᶜ := by
  let e : Finset (Point m) ≃ Finset (Point m) :=
    ⟨fun S => Sᶜ,fun S => Sᶜ,compl_compl,compl_compl⟩
  symm
  apply Fintype.sum_equiv e
  intro S
  have hh : (fun O : Finset (Point m) =>
      ∃ a : Message m r, a ≠ 0 ∧ ∀ x ∈ O, eval a x = 0) = bad m r :=
    funext fun O => propext (ambiguity r O).symm
  rw [hh]
  dsimp only [mass,e,Equiv.coe_fn_mk,fail]
  rw [card_compl, Nat.sub_sub_self (card_le_univ _), card_point, sub_sub_cancel, mul_comm (η^_)]

/-- Probability on a uniform layer is the exact fraction of bad masks. -/
theorem fixed_bad (m r k : ℕ) :
    fixed k (fail m r) =
    (((univ : Finset (Point m)).powersetCard k).filter (fun O => 0 < defect r O)).card /
    ((N m).choose k : ℝ) := by
  classical
  have hh (O : Finset (Point m)) : fail m r O = if 0 < defect r O then 1 else 0 := by
    by_cases h : 0 < defect r O <;> simp [fail, indicatorOf, bad, h]
  unfold fixed
  simp only [hh, card_point]
  rw [sum_boole (fun O : Finset (Point m) => 0 < defect r O)]

/-- At every odd log-length the half-rate order really occurs. -/
theorem half_rate (j : ℕ) : rate (2*j+1) j = 1/2 := by
  have h := k_dual (m:=2*j+1) (r:=j) (by omega)
  rw [show 2*j+1-1-j=j by omega] at h
  have he : (K (2*j+1) j : ℝ) + K (2*j+1) j = N (2*j+1) := by exact_mod_cast h
  rw [rate,div_eq_div_iff (N_pos_cast _).ne' (by norm_num)]
  linarith

theorem middle_nonempty (j : ℕ) (hj : 50000 ≤ 2*j+1) :
    scale (2*j+1) ≤ balance (2*j+1) j ∧
    rate (2*j+1) j + gapSize (2*j+1) 1 ≤ 1 := by
  let m := 2*j+1
  have hm : (50000:ℝ) ≤ m := by exact_mod_cast hj
  have hp (a : ℝ) (ha : 1/50000 ≤ a) : (N m:ℝ)^(-a) ≤ 1/2 := by
    rw [show (N m:ℝ) = (2:ℝ)^m by simp [N],
      ← Real.rpow_natCast_mul (by norm_num)]
    have he : (1:ℝ)/2 = (2:ℝ)^(-(1:ℝ)) := by
      rw [Real.rpow_neg (by norm_num),Real.rpow_one, one_div]
    rw [he]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [hm,ha]
  simp only [scale, balance, gapSize, one_mul, half_rate]
  have h := hp (1/50000) le_rfl
  change _ ≤ min _ _ ∧ 1/2 + (N m:ℝ)^(-(1/50000:ℝ)) ≤ 1
  rw [show (1:ℝ)-1/2=1/2 by norm_num, min_self]
  exact ⟨hp _ (by norm_num),by linarith⟩

end
end RM
