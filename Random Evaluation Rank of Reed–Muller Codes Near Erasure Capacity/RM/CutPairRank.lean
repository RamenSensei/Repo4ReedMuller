import RM.CutInvariant

/-!
Projecting away the last bit leaves one column per occupied pair.
On doubly occupied pairs, taking differences reveals an additional
rank contribution from the order one lower.
-/
namespace RM.Cut
open Finset FiberProduct Pivotal
noncomputable section

variable {d r : ℕ}

def lastBit (d : ℕ) : Fin (d+1) := ⟨d,Nat.lt_succ_self _⟩

def proj (u : Point (d+1)) : Point d := front (Nat.le_succ d) u

theorem proj_affine (d : ℕ) : affine (proj (d:=d)) := by
  intro i
  have he : (fun x : Point (d+1) => bit i (proj x)) = bit (Fin.castLE (Nat.le_succ d) i) :=
    funext fun _ => bit_front _ _ _
  rw [he]
  exact bit_mem _

def leftSide (O : Finset (Point (d+1))) := O.filter fun u => lastBit d ∉ u

def rightSide (O : Finset (Point (d+1))) := O.filter fun u => lastBit d ∈ u

def occupied (O : Finset (Point (d+1))) := O.image proj

def doubled (O : Finset (Point (d+1))) :=
  (leftSide O).image proj ∩ (rightSide O).image proj

theorem proj_ext {x y : Point (d+1)} (he : proj x = proj y)
    (hl : lastBit d ∈ x ↔ lastBit d ∈ y) : x = y := by
  ext i
  by_cases hi : i.val < d
  · let j : Fin d := ⟨i.val,hi⟩
    have hh : j ∈ proj x ↔ j ∈ proj y := by rw [he]
    simpa only [proj,front,mem_filter,mem_univ,true_and,
      show Fin.castLE (Nat.le_succ d) j = i from Fin.ext rfl] using hh
  · rwa [show i = lastBit d by exact Fin.ext (by unfold lastBit; simp; omega)]

theorem pair_card (O : Finset (Point (d+1))) :
    (occupied O).card + (doubled O).card = O.card := by
  have hl : Set.InjOn proj (↑(leftSide O) : Set (Point (d+1))) :=
    fun _ hx _ hy he => proj_ext he (iff_of_false (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have hr : Set.InjOn proj (↑(rightSide O) : Set (Point (d+1))) :=
    fun _ hx _ hy he => proj_ext he (iff_of_true (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have he : occupied O = (rightSide O).image proj ∪ (leftSide O).image proj := by
    rw [← image_union]
    have he : rightSide O ∪ leftSide O = O := by
      ext x
      simp only [rightSide,leftSide,mem_union,mem_filter]
      tauto
    rw [he]
    rfl
  rw [he,union_comm,doubled,card_union_add_card_inter,card_image_of_injOn hl,
    card_image_of_injOn hr,add_comm]
  exact card_filter_add_card_filter_not _

theorem pair_rank (r : ℕ) (O : Finset (Point (d+1))) :
    obsRank r (occupied O) + testRank d ((r:ℤ)-1) (doubled O) ≤ obsRank r O := by
  let D := doubled O
  let S := occupied O
  let C := LinearMap.range (test r O)
  have hl (x : D) : ∃ y : O, lastBit d ∉ y.val ∧ proj y.val = x.val := by
    obtain ⟨y,hy,h⟩ := mem_image.mp (mem_inter.mp x.property).1
    exact ⟨⟨y,(mem_filter.mp hy).1⟩,(mem_filter.mp hy).2,h⟩
  have hr (x : D) : ∃ y : O, lastBit d ∈ y.val ∧ proj y.val = x.val := by
    obtain ⟨y,hy,h⟩ := mem_image.mp (mem_inter.mp x.property).2
    exact ⟨⟨y,(mem_filter.mp hy).1⟩,(mem_filter.mp hy).2,h⟩
  let L := fun x => Classical.choose (hl x)
  let R := fun x => Classical.choose (hr x)
  have hL (x : D) : lastBit d ∉ (L x).val ∧ proj (L x).val = x.val :=
    Classical.choose_spec (hl x)
  have hR (x : D) : lastBit d ∈ (R x).val ∧ proj (R x).val = x.val :=
    Classical.choose_spec (hr x)
  let f : C →ₗ[Bit] (↥D → Bit) :=
    { toFun := fun g x => g.val (R x) - g.val (L x)
      map_add' := by
        intro u v
        funext x
        exact add_sub_add_comm _ _ _ _
      map_smul' := by
        intro c u
        funext x
        exact mul_sub c (u.val (R x)) (u.val (L x)) |>.symm }
  have hk : obsRank r S ≤ Module.finrank Bit (LinearMap.ker f) := by
    let e := fun y : O => (⟨proj y.val,mem_image_of_mem _ y.property⟩ : S)
    have he : Function.Surjective e := by
      intro x
      obtain ⟨y,hy,hy'⟩ := mem_image.mp x.property
      exact ⟨⟨y,hy⟩,Subtype.ext hy'⟩
    have hC (g : LinearMap.range (test r S)) : (fun y => g.val (e y)) ∈ C := by
      obtain ⟨a,ha⟩ := g.property
      have hh : eval a ∈ rm d r := mem_rm.mpr ⟨a,rfl⟩
      obtain ⟨b,hb⟩ := mem_rm.mp (pull (proj_affine d) hh)
      exact ⟨b,funext fun y => (congrFun hb y.val).trans (congrFun ha (e y))⟩
    let F : LinearMap.range (test r S) →ₗ[Bit] LinearMap.ker f :=
      { toFun := fun g => ⟨⟨fun y => g.val (e y),hC g⟩,LinearMap.mem_ker.mpr (by
          funext x
          change g.val (e (R x)) - g.val (e (L x)) = 0
          rw [show e (R x) = e (L x) from Subtype.ext ((hR x).2.trans (hL x).2.symm),sub_self])⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective F := by
      intro g h heq
      apply Subtype.ext
      funext x
      obtain ⟨y,rfl⟩ := he x
      exact congrFun (congrArg (fun u : LinearMap.ker f => u.val.val) heq) y
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hm : testRank d ((r:ℤ)-1) D ≤ Module.finrank Bit (LinearMap.range f) := by
    unfold testRank
    split
    · exact Nat.zero_le _
    next h =>
      have he : ((r:ℤ)-1).toNat + 1 = r := by omega
      apply Submodule.finrank_mono
      rintro _ ⟨a,rfl⟩
      have hh : eval a ∈ rm d ((r:ℤ)-1).toNat := mem_rm.mpr ⟨a,rfl⟩
      have hg := pointwise_mul (pull (proj_affine d) hh) (bit_mem (lastBit d))
      rw [he] at hg
      obtain ⟨b,hb⟩ := mem_rm.mp hg
      refine ⟨⟨test r O b,⟨b,rfl⟩⟩,?_⟩
      funext x
      change eval b (R x).val - eval b (L x).val = eval a x.val
      rw [hb]
      simp only [bit,(hL x).1,(hR x).1,(hR x).2,if_false,if_true,mul_one,mul_zero,sub_zero]
  have h := f.finrank_range_add_finrank_ker
  rw [add_comm] at h
  exact (Nat.add_le_add hk hm).trans_eq h

end
end RM.Cut
