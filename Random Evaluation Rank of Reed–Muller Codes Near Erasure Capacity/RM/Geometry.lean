import RM.Projection

/-! Geometry of the fibers selected by a mixed-minor deletion plan. -/
namespace RM.History
open Finset
noncomputable section

variable {m r : ℕ}

theorem Plan.next_live (a : Plan m r) (i : ℕ) :
    a.live (i+1) = a.live i \ a.fiber i := by
  ext u
  simp only [Plan.fiber, Plan.live, mem_filter, mem_univ, true_and, mem_sdiff,
    range_add_one, forall_mem_insert]
  tauto

theorem Plan.mem_fiber_iff (a : Plan m r) (i : ℕ) (hi : i < a.h) (u : Point m) :
    u ∈ a.fiber i ↔ label r u = a.target i := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _, fun j hj => ?_⟩
  rw [h]
  have hji := mem_range.mp hj
  exact fun he => (ne_of_gt hji) (a.injective hi (hji.trans hi) he)

theorem Plan.card_fiber (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    (a.fiber i).card = N (freeBits m r) := by
  let B := (univ : Finset (Fin (labelBits m r))).image (Fin.castLE a.bits)
  have hc : B.card = labelBits m r := by
    unfold B
    rw [card_image_of_injective _ (Fin.castLE_injective a.bits),
      card_univ, Fintype.card_fin]
  have hb (j : Fin m) : j ∈ B ↔ j.val < labelBits m r := by
    constructor
    · intro h
      obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact k.isLt
    · intro h
      exact mem_image.mpr ⟨⟨j.val,h⟩,mem_univ _,Fin.ext rfl⟩
  have he (u : Point m) : label r u = u ∩ B := by
    ext j
    simp only [label, mem_filter, mem_inter, hb]
  have ht : a.target i ⊆ B := by
    have hh := a.canonical i hi
    rw [he] at hh
    exact fun j hj => (mem_inter.mp (hh.symm ▸ hj)).2
  have hcard : (a.fiber i).card = ((univ \ B).powerset).card := by
    refine card_bij' (fun u _ => u \ B) (fun v _ => v ∪ a.target i) ?_ ?_ ?_ ?_
    · intro u _
      exact mem_powerset.mpr (fun j hj => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hj).2⟩)
    · intro v hv
      rw [a.mem_fiber_iff i hi, he]
      ext j
      constructor
      · intro hj
        obtain ⟨hj,hB⟩ := mem_inter.mp hj
        exact (mem_union.mp hj).elim
          (fun h => False.elim ((mem_sdiff.mp (mem_powerset.mp hv h)).2 hB)) id
      · exact fun h => mem_inter.mpr ⟨mem_union_right _ h,ht h⟩
    · intro u hu
      have hh := (a.mem_fiber_iff i hi u).mp hu
      rw [he] at hh
      rw [← hh, sdiff_union_inter]
    · intro v hv
      ext j
      constructor
      · intro hj
        obtain ⟨hj,hB⟩ := mem_sdiff.mp hj
        exact (mem_union.mp hj).elim id (fun h => False.elim (hB (ht h)))
      · exact fun h => mem_sdiff.mpr ⟨mem_union_left _ h, (mem_sdiff.mp (mem_powerset.mp hv h)).2⟩
  rw [hcard, card_powerset, card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, hc]
  rfl

theorem Plan.card_live (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) :
    ((a.live i).card : ℝ) = (a.state i).fibers * N (freeBits m r) := by
  induction i with
  | zero =>
    have h0 : a.live 0 = univ := by simp [Plan.live]
    rw [h0, card_univ, card_point, a.count, Nat.cast_zero, sub_zero]
    unfold M N freeBits
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_of_le a.bits]
  | succ i ih =>
    have hs : a.fiber i ⊆ a.live i := filter_subset _ _
    have hc := card_le_card hs
    rw [a.next_live, card_sdiff_of_subset hs, Nat.cast_sub hc,
      a.card_fiber i hi, ih (Nat.le_of_succ_le hi), a.count, a.count, Nat.cast_add, Nat.cast_one]
    ring

end
end RM.History

