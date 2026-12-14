import RM.FiberLabels
import RM.DualMean

/-!
The actual rank in a fiber of a mixed minor. The dual case uses
mask duality on two punctures of the original evaluation matrix.
-/
namespace RM.History
open Finset FiberProduct
noncomputable section

variable {m r : ℕ}

namespace FiberMinor

theorem primal (r : ℕ) (Z V S : Finset (Point m)) :
    minorRank r Z (V ∪ S) - minorRank r Z V = minorRank r (Z ∪ V) S := by
  have hh := rank_mono r (show Z ⊆ Z ∪ V from subset_union_left)
  unfold minorRank
  rw [← union_assoc]
  omega

theorem dual_drop (hr : r < m) (Z F S : Finset (Point m))
    (hf : S ⊆ F) (hd : Disjoint Z F) :
    S.card + minorRank r Z (F \ S) - minorRank r Z F =
      minorRank (m-1-r) (Z ∪ F)ᶜ S := by
  have hzs : ∀ u ∈ S, u ∉ Z := fun _ hu hz => disjoint_left.mp hd hz (hf hu)
  have he : Z ∪ (F \ S) = (Z ∪ F) \ S := by
    ext x
    by_cases h : x ∈ S
    · simp [h,hzs x h]
    · simp [h]
  have hc : (Z ∪ F)ᶜ ∪ S = (Z ∪ (F \ S))ᶜ := by
    rw [he]
    ext x
    simp only [mem_union,mem_compl,mem_sdiff]
    tauto
  have hcard : (Z ∪ (F \ S)).card + S.card = (Z ∪ F).card := by
    rw [he,card_sdiff_add_card_eq_card (hf.trans subset_union_right)]
  have h₁ := mask_duality hr (Z ∪ F)
  have h₂ := mask_duality hr (Z ∪ (F \ S))
  have h₃ := rank_nullity (m-1-r) (Z ∪ F)ᶜ
  have h₄ := rank_nullity (m-1-r) (Z ∪ (F \ S))ᶜ
  have h₅ := rank_mono r (show Z ⊆ Z ∪ F from subset_union_left)
  have h₆ := rank_mono r (show Z ⊆ Z ∪ (F \ S) from subset_union_left)
  unfold minorRank
  rw [hc]
  omega

theorem dual (hr : r < m) (Z U F S : Finset (Point m)) (hf : F ⊆ U)
    (hs : S ⊆ F) (hd : Disjoint Z F) :
    ((U \ F) ∪ S).card + minorRank r Z (U \ ((U \ F) ∪ S)) - minorRank r Z U -
      ((U \ F).card + minorRank r Z (U \ (U \ F)) - minorRank r Z U) =
      minorRank (m-1-r) (Z ∪ F)ᶜ S := by
  have he : U \ ((U \ F) ∪ S) = F \ S := by
    ext x
    by_cases h : x ∈ F
    · simp [h,hf h]
    · simp [h]
      tauto
  have hd' : Disjoint (U \ F) S :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (hs h')
  have hc := card_sdiff_add_card_eq_card hf
  have h := (minor_changes r Z hf).2
  rw [he,Finset.sdiff_sdiff_eq_self hf,card_union_of_disjoint hd',← dual_drop hr _ _ _ hs hd]
  omega

end FiberMinor

/-- Order of the original RM code in the chosen orientation. -/
def Plan.baseOrder (a : Plan m r) (i : ℕ) :=
  if a.rev i then m-1-r else r

theorem Plan.fiberRank_minor (a : Plan m r) (i : ℕ) (hr : r < m) (O : Finset (Point m)) :
    a.fiberRank i O = minorRank (a.baseOrder i) (a.forbidden i) (O ∩ a.fiber i) := by
  have hf : a.fiber i ⊆ a.live i := filter_subset _ _
  have hd : Disjoint (a.zeros i) (a.fiber i) :=
    disjoint_left.mpr fun _ hz h => a.zeros_exclusive i hz (hf h)
  simp only [Plan.fiberRank, Plan.orientedRank, Plan.forbidden, Plan.baseOrder]
  cases a.rev i
  · exact FiberMinor.primal _ _ _ _
  · exact FiberMinor.dual hr _ _ _ _ hf inter_subset_right hd

theorem Plan.order_eq (a : Plan m r) (i t : ℕ) (hr : r < m) :
    a.order i t = (a.baseOrder i : ℤ) - t := by
  unfold Plan.order Plan.baseOrder
  cases a.rev i
  · rfl
  · simp only [if_true]
    omega

/-- For every mask, the rank of the supported code is the ordinary
Reed–Muller rank of the corresponding free-coordinate mask. -/
theorem Plan.fiberRank_eq (a : Plan m r) (i : ℕ) (hi : i < a.h) (hr : r < m)
    {t : ℕ} (ht : a.firstOrder i t) (O : Finset (Point m)) :
    a.fiberRank i O =
      testRank (freeBits m r) (a.order i t) (a.freeMask i O) := by
  rw [a.fiberRank_minor i hr,← a.freeMask_image i hi,a.order_eq i t hr]
  exact slice_rank a.bits (a.firstOrder_first i ht) _ _ (a.forbidden_iff i hi) _

end
end RM.History
