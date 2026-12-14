import RM.ContactGrowth
import RM.CutSmall
import RM.CutLarge

/-! Interpretation of shortened dimensions on the actual mixed minor.
In orientation d, the removed labels of orientation d are punctures. -/
namespace RM.History
open Finset Cut FiberProduct
noncomputable section

variable {m r : ℕ}

def cutOrder (m r : ℕ) (d : Bool) : ℕ := if d then m-1-r else r

def Plan.cutRate (a : Plan m r) (i : ℕ) (d : Bool) : ℝ :=
  if d then 1 - (a.state i).rate else (a.state i).rate

def Plan.gone (a : Plan m r) (i : ℕ) (d : Bool) : Finset (Point m) :=
  cylinder a.bits (a.removed i d)

theorem Plan.mem_gone (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) (d : Bool) (x : Point m) :
    x ∈ a.gone i d ↔ ∃ j < i, a.rev j = d ∧ label r x = a.target j := by
  rw [Plan.gone,mem_cylinder,a.mem_removed]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  rw [a.front_iff j (hj.trans_le hi)]

theorem Plan.gone_true (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) :
    a.gone i true = a.zeros i := by
  ext x
  rw [a.mem_gone i hi]
  simp only [Plan.zeros,mem_filter,mem_univ,true_and,mem_range]

theorem Plan.gone_false (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) :
    a.gone i false = (a.zeros i ∪ a.live i)ᶜ := by
  ext x
  rw [a.mem_gone i hi,mem_compl,mem_union,← a.gone_true i hi,a.mem_gone i hi]
  simp only [Plan.live,mem_filter,mem_univ,true_and,mem_range]
  constructor
  · rintro ⟨j,hj,hjf,he⟩ (⟨k,hk,hkt,he'⟩|hl)
    · have h : j = k := a.injective (hj.trans_le hi) (hk.trans_le hi) (he.symm.trans he')
      rw [h,hkt] at hjf
      contradiction
    · exact hl j hj he
  · intro hn
    by_contra hh
    apply hn
    right
    intro j hj he
    cases h : a.rev j
    · exact hh ⟨j,hj,h,he⟩
    · exact hn (.inl ⟨j,hj,h,he⟩)

theorem Plan.zeros_disjoint (a : Plan m r) (i : ℕ) : Disjoint (a.zeros i) (a.live i) :=
  disjoint_left.mpr fun _ hz hl => a.zeros_exclusive i hz hl

/-- Dimension of the shortening on U in orientation d. -/
def Plan.shortDim (a : Plan m r) (i : ℕ) (d : Bool) (U : Finset (Point m)) :=
  minorRank (cutOrder m r d) (U ∪ a.gone i d)ᶜ U

theorem Plan.short_primal (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) {U : Finset (Point m)}
    (hu : U ⊆ a.live i) :
    a.shortDim i false U =
      minorRank r (a.zeros i) (a.live i) - minorRank r (a.zeros i) (a.live i \ U) := by
  have he : (U ∪ a.gone i false)ᶜ = a.zeros i ∪ (a.live i \ U) := by
    rw [a.gone_false i hi]
    ext x
    by_cases h : x ∈ U
    · have hz : x ∉ a.zeros i := fun hx => a.zeros_exclusive i hx (hu h)
      simp [h,hz]
    · simp [h]
  rw [Plan.shortDim,he,← FiberMinor.primal,sdiff_union_of_subset hu]
  rfl

theorem Plan.short_dual (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) (hr : r < m)
    {U : Finset (Point m)} (hu : U ⊆ a.live i) :
    a.shortDim i true U = U.card - minorRank r (a.zeros i) U := by
  have hd : Disjoint (a.zeros i) U := (a.zeros_disjoint i).mono_right hu
  rw [Plan.shortDim,a.gone_true i hi,union_comm]
  change minorRank (m-1-r) (a.zeros i ∪ U)ᶜ U = _
  rw [← FiberMinor.dual_drop hr _ _ _ (Subset.refl _) hd]
  have he : minorRank r (a.zeros i) (U \ U) = 0 := by simp [minorRank]
  rw [he,add_zero]

theorem Plan.dimension_bound (a : Plan m r) (i : ℕ) :
    let k := minorRank r (a.zeros i) (a.live i)
    k ≤ K m r ∧ K m r + (a.live i).card ≤ k + N m := by
  let Z := a.zeros i
  let L := a.live i
  have he := rank_nullity r (Z ∪ L)
  have hc := (defect_bounds r (Z ∪ L)).2
  rw [card_union_of_disjoint (a.zeros_disjoint i)] at hc
  have hd := card_le_univ (Z ∪ L)
  rw [card_union_of_disjoint (a.zeros_disjoint i),card_point] at hd
  have hz := rank_le_size r Z
  change obsRank r (Z ∪ L) - obsRank r Z ≤ _ ∧ K m r + L.card ≤
    obsRank r (Z ∪ L) - obsRank r Z + N m
  dsimp only [Z,L] at *
  omega

end
end RM.History
