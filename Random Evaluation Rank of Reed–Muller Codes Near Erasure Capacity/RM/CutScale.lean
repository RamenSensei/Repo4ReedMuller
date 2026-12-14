import RM.CutHistory

/-!
The deletion fraction i/M bounds rate drift in both orientations. We
compare the large-union projection cost and the small-union coefficient
cost with the available margins before the deletions.
-/
namespace RM.History
open Finset Cut
noncomputable section

variable {m r : ℕ}

theorem cutOrder_lt (hr : r < m) (d : Bool) : cutOrder m r d < m := by
  cases d
  · exact hr
  · change m-1-r < m
    omega

theorem cut_balance (hr : r < m) (d : Bool) :
    balance m (cutOrder m r d) = balance m r := by
  cases d
  · rfl
  · exact dual_balance hr

theorem Plan.label_length (a : Plan m r) :
    M m r * N (freeBits m r) = (N m:ℝ) := by
  unfold M N freeBits
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,← pow_add,
    Nat.add_sub_of_le a.bits]

theorem Plan.cutRate_mem (a : Plan m r) (i : ℕ) (d : Bool) :
    a.cutRate i d ∈ Set.Icc (0:ℝ) 1 := by
  have h := (a.corner i).rate_mem
  cases d
  · exact h
  · exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

theorem Plan.cut_budget (a : Plan m r) (i : ℕ) (hi : i ≤ a.h)
    (hr : r < m) (d : Bool) (hc : (i:ℝ) ≤ Cut.budget m r * M m r) :
    rate m (cutOrder m r d) - Cut.budget m r ≤ a.cutRate i d := by
  have hdim := a.dimension_bound i
  have h₁ : (minorRank r (a.zeros i) (a.live i):ℝ) ≤ K m r := by
    exact_mod_cast hdim.1
  have h₂ : (K m r:ℝ) + (a.live i).card ≤ minorRank r (a.zeros i) (a.live i) + (N m:ℝ) := by
    exact_mod_cast hdim.2
  rw [← a.dimension i hi] at h₁ h₂
  have h₃ : (N m:ℝ) * rate m (cutOrder m r d) ≤
      (a.live i).card * a.cutRate i d + ((N m:ℝ)-(a.live i).card) := by
    cases d
    · change (N m:ℝ) * rate m r ≤ (a.live i).card * (a.state i).rate + _
      rw [N_mul_rate]
      linarith only [h₂]
    · change (N m:ℝ) * rate m (m-1-r) ≤ (a.live i).card * (1-(a.state i).rate) + _
      rw [dual_rate hr,mul_sub,mul_one,N_mul_rate]
      linarith only [h₁]
  have h₄ : (N m:ℝ)-(a.live i).card ≤ Cut.budget m r * N m := by
    have hh := mul_le_mul_of_nonneg_right hc (N_pos_cast (freeBits m r)).le
    rw [mul_assoc,a.label_length] at hh
    rw [a.card_live i hi,a.count,sub_mul,a.label_length]
    linarith only [hh]
  have h₅ : ((a.live i).card:ℝ) ≤ N m := by
    exact_mod_cast (card_le_univ _).trans_eq (card_point m)
  apply le_of_mul_le_mul_left _ (N_pos_cast m)
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h₅ (a.cutRate_mem i d).1]

/-- The deletion budget uses the actual number i of earlier deletions,
in place of its upper estimate M times theta. -/
structure Plan.CutInput (a : Plan m r) (i j : ℕ) (u₀ : ℝ) : Prop where
  cutoff : u₀ ∈ Set.Icc (0:ℝ) 1
  sparse : (i:ℝ) ≤ Cut.budget m r * (u₀ * M m r)
  small : ∀ d : Bool, ∀ Z : Finset (Point (labelBits m r)),
    cylinder a.bits Z ⊆ a.live i → (Z.card:ℝ) ≤ u₀ * M m r →
    (defect j (Z ∪ a.removed i d)ᶜ : ℝ) ≤ (20/100000) * balance m r * Z.card
  margin : ∀ d : Bool, Overlap.rate (freeBits m r) ((cutOrder m r d:ℤ)-(j+1:ℕ)) +
    (22/100000) * balance m r ≤ rate m (cutOrder m r d)

namespace Plan.CutInput
variable {a : Plan m r} {i j : ℕ} {u₀ : ℝ}

theorem cost (h : a.CutInput i j u₀) :
    (i:ℝ) ≤ Cut.budget m r * M m r :=
  h.sparse.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by unfold M; positivity) h.cutoff.2) (budget_nonneg _ _))

theorem paid (h : a.CutInput i j u₀) (d : Bool) (Z : Finset (Point (labelBits m r)))
    (hz : u₀ * M m r ≤ (Z.card:ℝ)) :
    ((a.gone i d).card:ℝ) ≤ Cut.budget m r * (cylinder a.bits Z).card := by
  have hc : ((a.removed i d).card:ℝ) ≤ i := by
    exact_mod_cast (card_image_le.trans (card_filter_le _ _)).trans_eq (card_range i)
  have he := hc.trans (h.sparse.trans (mul_le_mul_of_nonneg_left hz (budget_nonneg _ _)))
  rw [Plan.gone,cylinder_card,cylinder_card,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (N_pos_cast _).le

theorem gap (h : a.CutInput i j u₀) (hr : r < m) (d : Bool) :
    (20/100000) * balance m r +
      Overlap.rate (freeBits m r) ((cutOrder m r d:ℤ)-(j+1:ℕ)) ≤
      rate m (cutOrder m r d) - Cut.budget m r := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hb : Cut.budget m r ≤ balance m r / 1000000 := by
    exact div_le_div_of_nonneg_left (bal_nonneg _ _) (by norm_num)
      (by linarith only [hm])
  linarith only [h.margin d,hb,bal_nonneg m r]

theorem small_cut (h : a.CutInput i j u₀) (hi : i ≤ a.h) (hr : r < m) (d : Bool)
    (Z : Finset (Point (labelBits m r))) (hZ : cylinder a.bits Z ⊆ a.live i)
    (hz : 2*(cylinder a.bits Z).card ≤ N m) :
    (a.shortDim i d (cylinder a.bits Z) : ℝ) ≤ a.cutRate i d * (cylinder a.bits Z).card := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (a.cut_budget i hi hr d h.cost) (Nat.cast_nonneg _))
  rcases le_total (Z.card:ℝ) (u₀ * M m r) with hl | hl
  · have hh := small_union a.bits Z (a.removed i d) (cutOrder m r d) j (h.small d Z hZ hl)
    have he : cylinder a.bits (Z ∪ a.removed i d) = cylinder a.bits Z ∪ a.gone i d := by
      ext z
      simp only [mem_cylinder,mem_union,Plan.gone]
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (h.gap hr d) (Nat.cast_nonneg _))
  · have he : Cut.budget m (cutOrder m r d) = Cut.budget m r := by
      rw [Cut.budget,Cut.budget,cut_balance hr]
    have hp := h.paid d Z hl
    rw [← he] at hp
    have hh := large_union (cutOrder_lt hr d) (cylinder a.bits Z) (a.gone i d) hz hp
    rw [he] at hh
    exact hh

end Plan.CutInput
end
end RM.History
