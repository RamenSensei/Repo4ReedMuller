import RM.Fiber
import RM.Dependency

/-! The largest maximizer of the rank deficit is fixed by all
automorphisms of the tested rank function. -/
namespace RM.Cut
open Finset History History.Dependency
open scoped symmDiff
noncomputable section

variable {E : Type} [DecidableEq E]

theorem largest {k : Finset E → ℕ} (h : RankSubmod k) (U : Finset E) (R : ℝ) :
    ∃ S ⊆ U, (∀ T ⊆ U, R * T.card - k T ≤ R * S.card - k S) ∧
      ∀ T ⊆ U, R * T.card - k T = R * S.card - k S → T ⊆ S := by
  let f := fun T : Finset E => R * T.card - k T
  have hn : U.powerset.Nonempty := ⟨U,mem_powerset.mpr (Subset.refl _)⟩
  obtain ⟨Q,hQ,hmax⟩ := U.powerset.exists_max_image f hn
  let C := U.powerset.filter fun T => f T = f Q
  obtain ⟨S,hS,hcard⟩ := C.exists_max_image Finset.card ⟨Q,mem_filter.mpr ⟨hQ,rfl⟩⟩
  obtain ⟨hs,hf⟩ := mem_filter.mp hS
  have hs' := mem_powerset.mp hs
  have hm (T : Finset E) (hT : T ⊆ U) : f T ≤ f S :=
    (hmax _ (mem_powerset.mpr hT)).trans_eq hf.symm
  refine ⟨S,hs',hm,?_⟩
  intro T ht he
  have hu : S ∪ T ⊆ U := union_subset hs' ht
  have hi : S ∩ T ⊆ U := inter_subset_left.trans hs'
  have hc : ((S ∪ T).card : ℝ) + (S ∩ T).card = S.card + T.card := by
    exact_mod_cast card_union_add_card_inter S T
  have hr : (k (S ∩ T) : ℝ) + k (S ∪ T) ≤ k S + k T := by
    exact_mod_cast h S T
  have hu' : f (S ∪ T) = f S := by
    apply le_antisymm (hm _ hu)
    have hh := hm _ hi
    unfold f at hh ⊢
    linarith only [congrArg (fun z : ℝ => R*z) hc,hh,he,hr]
  have he' : S = S ∪ T := eq_of_subset_of_card_le subset_union_left
    (hcard _ (mem_filter.mpr ⟨mem_powerset.mpr hu,hu'.trans hf⟩))
  exact subset_union_right.trans he'.symm.le

variable {m : ℕ}

theorem homogeneous (r : ℕ) (T : Finset (Point m)) :
    rate m r * T.card ≤ (obsRank r T : ℝ) := by
  obtain ⟨S,_,hm,hl⟩ := largest (rank_submod m r) univ (rate m r)
  apply sub_nonpos.mp
  apply (hm T (subset_univ _)).trans
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,card_empty,Nat.cast_zero,mul_zero]
    exact sub_nonpos.mpr (Nat.cast_nonneg _)
  have he : S = univ := by
    apply eq_univ_of_forall
    intro y
    let z := x ∆ y
    have hc : (translate z S).card = S.card := card_image_of_injective _ (injective z)
    refine hl (translate z S) (subset_univ _) ?_ ?_
    · rw [hc,Dependency.rank]
    · exact mem_image.mpr ⟨x,hx,symmDiff_symmDiff_cancel_left _ _⟩
  have hr := rank_nullity r (univ : Finset (Point m))
  rw [full,add_zero] at hr
  rw [he,card_univ,card_point,hr,mul_comm,N_mul_rate,sub_self]

theorem homogeneous_test (j : ℤ) (T : Finset (Point m)) :
    Overlap.rate m j * T.card ≤ (FiberProduct.testRank m j T : ℝ) := by
  rw [← FiberProduct.full_rate,FiberProduct.testRank,FiberProduct.testRank]
  split
  · simp
  · have hr := rank_nullity j.toNat (univ : Finset (Point m))
    rw [full,add_zero] at hr
    rw [hr]
    exact homogeneous _ _

end
end RM.Cut
