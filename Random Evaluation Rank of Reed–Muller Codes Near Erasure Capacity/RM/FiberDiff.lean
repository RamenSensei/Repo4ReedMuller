import RM.FiberMean

/-!
For a fixed shear, adding one site affects only its own cell. A second
site can affect this marginal rank only when the two cell labels agree.
-/
namespace RM
open Finset
noncomputable section

namespace FiberProduct
open History

theorem testRank_change {d : ℕ} (j : ℤ) (y : Point d) (O : Finset (Point d)) :
    (testRank d j (insert y O) : ℝ) - testRank d j O ∈ Set.Icc (0:ℝ) 1 := by
  unfold testRank
  split
  · simp
  · have h₁ := rank_mono j.toNat (subset_insert y O)
    have h₂ := defect_loss j.toNat (subset_insert y O)
    have h₃ := rank_nullity j.toNat O
    have h₄ := rank_nullity j.toNat (insert y O)
    have hc := card_insert_le y O
    have hb : obsRank j.toNat (insert y O) ≤ 1 + obsRank j.toNat O := by omega
    exact ⟨sub_nonneg.mpr (by exact_mod_cast h₁),sub_le_iff_le_add.mpr (by exact_mod_cast hb)⟩

end FiberProduct

namespace History
open FiberProduct

variable {m r u : ℕ}

theorem Plan.testCell_inter (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (hu : u ≤ freeBits m r) (A : Mat u (freeBits m r-u)) (O : Finset (Point m)) (v : Point u) :
    a.testCell i hu A (O ∩ a.fiber i) v = a.testCell i hu A O v := by
  ext y
  simp [Plan.testCell,a.cellSite_fiber i hi]

theorem Plan.shearSum_le (a : Plan m r) (i : ℕ) (hi : i < a.h) (hr : r < m)
    {t : ℕ} (ht : a.firstOrder i t) (hu : u ≤ freeBits m r)
    (A : Mat u (freeBits m r-u)) (O : Finset (Point m)) :
    a.shearSum i t hu A (O ∩ a.fiber i) ≤ a.fiberRank i O := by
  simp only [Plan.shearSum,a.testCell_inter i hi]
  exact_mod_cast a.triangular i hi hr ht hu A O

theorem Plan.testCell_same (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (hu : u ≤ freeBits m r) (A : Mat u (freeBits m r-u)) {x : Point m}
    (hx : x ∈ a.fiber i) (O : Finset (Point m)) :
    a.testCell i hu A (insert x O) (slot hu A x) =
      insert (position r u x) (a.testCell i hu A O (slot hu A x)) := by
  ext y
  have he : a.cellSite i hu A (slot hu A x) y = x ↔ y = position r u x := by
    constructor
    · intro h
      rw [← h,a.cellSite_position]
    · rintro rfl
      exact a.slot_position_site i hi hu A hx
  simp only [Plan.testCell,mem_filter,mem_univ,true_and,mem_insert,he]

theorem Plan.testCell_other (a : Plan m r) (i : ℕ)
    (hu : u ≤ freeBits m r) (A : Mat u (freeBits m r-u)) {x : Point m}
    (O : Finset (Point m)) {v : Point u} (hv : v ≠ slot hu A x) :
    a.testCell i hu A (insert x O) v = a.testCell i hu A O v := by
  ext y
  have he : a.cellSite i hu A v y ≠ x := by
    intro h
    exact hv ((a.cellSite_slot i hu A v y).symm.trans (congrArg (slot hu A) h))
  simp only [Plan.testCell,mem_filter,mem_insert,he,false_or]

theorem Plan.shearSum_diff (a : Plan m r) (i t : ℕ) (hi : i < a.h)
    (hu : u ≤ freeBits m r) (A : Mat u (freeBits m r-u)) {x : Point m}
    (hx : x ∈ a.fiber i) (O : Finset (Point m)) :
    a.shearSum i t hu A (insert x O) - a.shearSum i t hu A O =
      let v := slot hu A x
      let S := a.testCell i hu A O v
      let j := a.order i t-v.card
      (testRank (freeBits m r-u) j (insert (position r u x) S) : ℝ) -
        testRank (freeBits m r-u) j S := by
  unfold Plan.shearSum
  rw [← sum_sub_distrib,sum_eq_single_of_mem (slot hu A x) (mem_univ _)]
  · rw [a.testCell_same i hi hu A hx]
  · intro v _ hv
    rw [a.testCell_other i hu A O hv,sub_self]

theorem Plan.shearSum_change (a : Plan m r) (i t : ℕ) (hi : i < a.h)
    (hu : u ≤ freeBits m r) (A : Mat u (freeBits m r-u)) {x : Point m}
    (hx : x ∈ a.fiber i) (O : Finset (Point m)) :
    a.shearSum i t hu A (insert x O) - a.shearSum i t hu A O ∈ Set.Icc (0:ℝ) 1 := by
  rw [a.shearSum_diff i t hi hu A hx O]
  exact testRank_change _ _ _

theorem Plan.shearSum_mixed (a : Plan m r) (i t : ℕ) (hi : i < a.h)
    (hu : u ≤ freeBits m r) (A : Mat u (freeBits m r-u)) {x : Point m}
    (hx : x ∈ a.fiber i) (z : Point m) (O : Finset (Point m)) :
    (a.shearSum i t hu A (insert x O) - a.shearSum i t hu A O) -
      (a.shearSum i t hu A (insert x (insert z O)) - a.shearSum i t hu A (insert z O)) ≤
      if slot hu A x = slot hu A z then 1 else 0 := by
  split
  next =>
    exact (sub_le_self _ (a.shearSum_change i t hi hu A hx (insert z O)).1).trans
      (a.shearSum_change i t hi hu A hx O).2
  next h =>
    simp only [a.shearSum_diff i t hi hu A hx,a.testCell_other i hu A O h,sub_self,le_refl]

end History
end
end RM
