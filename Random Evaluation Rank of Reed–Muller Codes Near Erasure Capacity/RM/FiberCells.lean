import RM.FiberRank

/-!
Triangular rank comparison for a cube split into cells. The mask is
arbitrary. There are no assumptions about independence between cells.
-/
namespace RM.FiberProduct
open Finset History
noncomputable section

variable {m b r : ℕ}

/-- The first degree of a polynomial supported above x and nonzero at x
is the size of x. The monomial of index x attains it. -/
theorem first_monomial (x : Point b) : first (fun z => x ⊆ z) x x.card := by
  constructor
  · let c := fun z : Point b => if z = x then (1:Bit) else 0
    have hc : degreeLE x.card c := by
      intro z hz
      have hn : z ≠ x := by rintro rfl; exact lt_irrefl _ hz
      exact if_neg hn
    have he (z : Point b) : zeta c z = if x ⊆ z then 1 else 0 := by
      rw [zeta,sum_eq_single_of_mem x (mem_univ _)]
      · simp [c]
      · intro y _ h
        simp [c,h]
    refine ⟨zeta c,mem_iff.mpr ⟨c,hc,rfl⟩,by simp [he],?_⟩
    intro z hz
    by_contra hn
    exact hz (by rw [he,if_neg hn])
  · rintro j hj ⟨w,hw,hx,hs⟩
    obtain ⟨c,hc,rfl⟩ := mem_iff.mp hw
    have hz (I : Point b) (hi : ¬ x ⊆ I) : c I = 0 := by
      induction I using Finset.strongInductionOn with
      | _ I ih =>
        have he : zeta c I = 0 := by_contra fun hn => hi (hs _ hn)
        rw [zeta,sum_eq_single_of_mem I (mem_univ _),if_pos (Subset.refl _)] at he
        · exact he
        · intro J _ hn
          split
          next h => exact ih J ⟨h,fun h' => hn (Subset.antisymm h h')⟩ (fun h' => hi (h'.trans h))
          next => rfl
    apply hx
    refine sum_eq_zero fun I _ => ?_
    split
    next hi =>
      by_cases h : x ⊆ I
      · exact hc I (by rw [Subset.antisymm hi h]; exact hj)
      · exact hz I h
    next => rfl

theorem minor_antitone (r : ℕ) {D E : Finset (Point m)} (h : D ⊆ E) (A : Finset (Point m)) :
    minorRank r E A ≤ minorRank r D A := by
  have hh := rank_submod m r (D ∪ A) E
  have hu : (D ∪ A) ∪ E = E ∪ A := by
    rw [union_comm _ E,← union_assoc,union_eq_left.mpr h]
  rw [hu] at hh
  have hi := rank_mono r (show D ⊆ (D ∪ A) ∩ E from subset_inter subset_union_left h)
  unfold minorRank
  omega

/-- The mask on the cell with label x, expressed in free coordinates. -/
def cell (hb : b ≤ m) (O : Finset (Point m)) (x : Point b) : Finset (Point (m-b)) :=
  univ.filter fun y => join hb x y ∈ O

def selected (hb : b ≤ m) (O : Finset (Point m)) (S : Finset (Point b)) :=
  O.filter fun u => front hb u ∈ S

theorem selected_insert (hb : b ≤ m) (O : Finset (Point m)) (S : Finset (Point b))
    (x : Point b) :
    selected hb O (insert x S) = selected hb O S ∪ (cell hb O x).image (join hb x) := by
  ext u
  constructor
  · intro hu
    obtain ⟨ho,hs⟩ := mem_filter.mp hu
    rcases mem_insert.mp hs with h|h
    · have he : join hb x (back b u) = u := by rw [← h,join_proj]
      exact mem_union_right _ (mem_image.mpr
        ⟨_,mem_filter.mpr ⟨mem_univ _,he.symm ▸ ho⟩,he⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ho,h⟩)
  · intro hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨ho,hs⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨ho,mem_insert_of_mem hs⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hy).2,mem_insert.mpr (.inl (front_join _ _ _))⟩

theorem selected_step (hb : b ≤ m) (O : Finset (Point m)) (S : Finset (Point b))
    (x : Point b) (hx : x ∉ S) (hm : ∀ y ∈ S, y.card ≤ x.card) :
    obsRank r (selected hb O S) + testRank (m-b) ((r:ℤ)-x.card) (cell hb O x) ≤
      obsRank r (selected hb O (insert x S)) := by
  let E := univ.filter fun u : Point m => ¬ x ⊆ front hb u
  have he (z : Point m) : z ∈ E ↔ ¬x ⊆ front hb z := by simp only [E,mem_filter,mem_univ,true_and]
  have hs : selected hb O S ⊆ E := by
    intro z hz
    apply (he z).mpr
    intro h
    have hu := (mem_filter.mp hz).2
    exact hx ((eq_of_subset_of_card_le h (hm _ hu)).symm ▸ hu)
  rw [← slice_rank hb (first_monomial x) r E he,selected_insert]
  have hi := minor_antitone r hs ((cell hb O x).image (join hb x))
  have hl := rank_mono r (show selected hb O S ⊆
      selected hb O S ∪ (cell hb O x).image (join hb x) from subset_union_left)
  unfold minorRank at hi ⊢
  omega

theorem selected_rank (hb : b ≤ m) (O : Finset (Point m)) (S : Finset (Point b)) :
    ∑ x ∈ S, testRank (m-b) ((r:ℤ)-x.card) (cell hb O x) ≤ obsRank r (selected hb O S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      exact Nat.zero_le _
    obtain ⟨x,hx,hm⟩ := S.exists_max_image Finset.card h
    have hs := selected_step (r:=r) hb O (S.erase x) x (notMem_erase x S)
      (fun y hy => hm y (mem_of_mem_erase hy))
    rw [insert_erase hx] at hs
    rw [← sum_erase_add _ _ hx]
    exact (Nat.add_le_add_right (ih _ (erase_ssubset hx)) _).trans hs

/-- Sum of independent-cell rank tests is a deterministic lower bound on
the actual rank. The order can be negative, including in the full cube. -/
theorem triangular (hb : b ≤ m) (j : ℤ) (O : Finset (Point m)) :
    ∑ x : Point b, testRank (m-b) (j-x.card) (cell hb O x) ≤ testRank m j O := by
  by_cases hj : j < 0
  · have hh (x : Point b) : j - x.card < 0 := by omega
    simp [testRank,hj,hh]
  · have hs : selected hb O univ = O := by ext; simp [selected]
    have h := selected_rank (r:=j.toNat) hb O univ
    rw [hs, Int.toNat_of_nonneg (le_of_not_gt hj)] at h
    exact h.trans_eq (if_neg hj).symm

end
end RM.FiberProduct
