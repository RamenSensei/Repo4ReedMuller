import RM.CutPair

/-!
Large unions require a quantitative rank surplus on the original
cube. We charge every old puncture once via the observation rank.
-/
namespace RM.Cut
open Finset History
noncomputable section

variable {m r : ℕ}

theorem dual_balance (hr : r < m) : balance m (m-1-r) = balance m r := by
  rw [balance,dual_rate hr,sub_sub_cancel,min_comm,balance]

theorem supported_surplus (hr : r < m) (U : Finset (Point m)) :
    (defect r Uᶜ : ℝ) + (balance m r / (2*m)) * U.card * (1-(U.card:ℝ)/N m) ≤
      rate m r * U.card := by
  have hd := pair_surplus (m:=m) (r:=m-1-r) (by omega) U
  rw [dual_rate hr,dual_balance hr] at hd
  have h := mask_duality (m:=m) (r:=m-1-r) (by omega) U
  rw [show m-1-(m-1-r)=r by omega] at h
  have hh : (obsRank (m-1-r) U:ℝ) + defect r Uᶜ = U.card := by exact_mod_cast h
  linarith only [hd,hh]

theorem lift_upper (r : ℕ) (U P : Finset (Point m)) :
    minorRank r (U ∪ P)ᶜ U ≤ defect r Uᶜ + P.card := by
  have h : (U ∪ P)ᶜ ⊆ Uᶜ := by
    intro x hx
    exact mem_compl.mpr (fun h => (mem_compl.mp hx) (mem_union_left _ h))
  have hc : Uᶜ.card ≤ (U ∪ P)ᶜ.card + P.card := by
    have hu : Uᶜ ⊆ (U ∪ P)ᶜ ∪ P := by
      intro x hx
      by_cases hp : x ∈ P
      · exact mem_union_right _ hp
      · exact mem_union_left _ (mem_compl.mpr fun h =>
          (mem_union.mp h).elim (mem_compl.mp hx) hp)
    exact (card_le_card hu).trans (card_union_le _ _)
  have he := defect_loss r h
  have hh := rank_nullity r (U ∪ P)ᶜ
  have hk := rank_nullity r ((U ∪ P)ᶜ ∪ U)
  unfold minorRank
  omega

theorem bal_nonneg (m r : ℕ) : 0 ≤ balance m r :=
  le_min (rate_mem m r).1 (sub_nonneg.mpr (rate_mem m r).2)

def budget (m r : ℕ) : ℝ := balance m r / (1000000*m)

theorem budget_nonneg (m r : ℕ) : 0 ≤ budget m r :=
  div_nonneg (bal_nonneg _ _) (by positivity)

theorem large_union (hr : r < m) (U P : Finset (Point m)) (hu : 2*U.card ≤ N m)
    (hp : (P.card:ℝ) ≤ budget m r * U.card) :
    (minorRank r (U ∪ P)ᶜ U : ℝ) ≤ (rate m r - budget m r) * U.card := by
  have hn := N_pos_cast m
  have hl : (1:ℝ)/2 ≤ 1 - (U.card:ℝ)/N m := by
    have hb : (U.card:ℝ) / N m ≤ 1/2 := by
      rw [div_le_div_iff₀ hn (by norm_num),one_mul,mul_comm]
      exact_mod_cast hu
    linarith only [hb]
  have h₀ : 0 ≤ balance m r / (2*m) * (U.card:ℝ) :=
    mul_nonneg (div_nonneg (bal_nonneg _ _) (by positivity)) (Nat.cast_nonneg _)
  have h₁ : balance m r / (2*m) = 500000 * budget m r := by
    have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    unfold budget
    field_simp
    ring
  have h₂ : (minorRank r (U ∪ P)ᶜ U:ℝ) ≤ defect r Uᶜ + (P.card:ℝ) := by
    exact_mod_cast lift_upper r U P
  have hc := (add_le_add_right (mul_le_mul_of_nonneg_left hl h₀) (defect r Uᶜ:ℝ)).trans
    (supported_surplus hr U)
  rw [h₁] at hc
  linarith only [h₂,hc,hp,Nat.cast_nonneg (α:=ℝ) P.card]

end
end RM.Cut
