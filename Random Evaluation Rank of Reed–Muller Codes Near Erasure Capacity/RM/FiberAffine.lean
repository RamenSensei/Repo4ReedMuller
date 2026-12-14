import RM.FiberCells

/-!
Arbitrary affine changes of cell coordinates. The rank comparison only
uses that every output coordinate has degree at most one. For a random
affine permutation it applies separately to every realization.
-/
namespace RM.FiberProduct
open Finset Pivotal
noncomputable section

variable {m d r s : ℕ}

theorem pointwise_mul {g h : Point m → Bit} (hg : g ∈ rm m r) (hh : h ∈ rm m s) :
    (fun x => g x * h x) ∈ rm m (r+s) := by
  obtain ⟨a,rfl⟩ := mem_rm.mp hh
  have he : (fun x => g x * eval a x) =
      ∑ I : Index m s, a I • restrictMono id I.val g := by
    funext x
    simp only [eval,mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,restrictMono,id_eq]
    refine sum_congr rfl fun I _ => ?_
    split
    · exact mul_comm _ _
    · simp
  rw [he]
  exact (rm _ _).sum_mem fun I _ => (rm _ _).smul_mem _ (rm_mul hg _ I.property)

def bit (i : Fin m) (x : Point m) : Bit := if i ∈ x then 1 else 0

def affine (A : Point d → Point m) : Prop :=
  ∀ i : Fin m, (fun x => bit i (A x)) ∈ rm d 1

theorem one_mem (d : ℕ) : (fun _ : Point d => (1:Bit)) ∈ rm d 0 := by
  refine mem_iff.mpr ⟨fun I => if I = ∅ then 1 else 0,?_,?_⟩
  · intro I hi
    exact if_neg (card_pos.mp hi).ne_empty
  · funext x
    rw [zeta,sum_eq_single_of_mem ∅ (mem_univ _)]
    · simp
    · intro I _ h
      simp [h]

theorem bit_mem (i : Fin m) : bit i ∈ rm m 1 := by
  have h' := rm_mul (one_mem m) {i} (show ({i} : Point m).card ≤ 1 by simp)
  have he : restrictMono id {i} (fun _ => (1:Bit)) = bit i := by
    funext x
    simp [restrictMono,bit]
  rw [he] at h'
  exact h'

theorem pull_monomial {A : Point d → Point m} (hA : affine A) (I : Point m) :
    (fun x => if I ⊆ A x then (1:Bit) else 0) ∈ rm d I.card := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [card_empty,empty_subset,if_true]
    exact one_mem _
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi]
    have he : (fun x => if insert i I ⊆ A x then (1:Bit) else 0) =
        fun x => (if I ⊆ A x then 1 else 0) * bit i (A x) := by
      funext x
      by_cases h : i ∈ A x <;> simp [h,insert_subset_iff,bit]
    rw [he]
    exact pointwise_mul ih (hA i)

theorem pull {A : Point d → Point m} (hA : affine A) {w : Point m → Bit}
    (hw : w ∈ rm m r) : (fun x => w (A x)) ∈ rm d r := by
  obtain ⟨a,rfl⟩ := mem_rm.mp hw
  have he : (fun x => eval a (A x)) =
      ∑ I : Index m r, a I • (fun x => if I.val ⊆ A x then (1:Bit) else 0) := by
    funext x
    simp [Finset.sum_apply,eval]
  rw [he]
  exact (rm _ _).sum_mem fun I _ =>
    (rm _ _).smul_mem _ (raise (pull_monomial hA _) I.property)

theorem rank_image {A : Point d → Point m} (hA : affine A) (O : Finset (Point d)) :
    obsRank r (O.image A) ≤ obsRank r O := by
  let e : ↥O → ↥(O.image A) := fun x => ⟨A x.val,mem_image_of_mem _ x.property⟩
  have he : Function.Surjective e := by
    intro x
    obtain ⟨y,hy,hy'⟩ := mem_image.mp x.property
    exact ⟨⟨y,hy⟩,Subtype.ext hy'⟩
  have ht (w : LinearMap.range (test r (O.image A))) :
      (fun x => w.val (e x)) ∈ LinearMap.range (test r O) := by
    obtain ⟨u,hu⟩ := w.property
    obtain ⟨v,hv⟩ := mem_rm.mp (pull hA
      (mem_rm.mpr (show ∃ a : Message m r, eval a = eval u from ⟨u,rfl⟩)))
    exact ⟨v,funext fun x => (congrFun hv x.val).trans (congrFun hu (e x))⟩
  let f : LinearMap.range (test r (O.image A)) →ₗ[Bit] LinearMap.range (test r O) :=
    { toFun := fun w => ⟨fun x => w.val (e x),ht w⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext j
    obtain ⟨k,rfl⟩ := he j
    exact congrFun (congrArg Subtype.val h) k
  exact LinearMap.finrank_le_finrank_of_injective hf

theorem triangular_image {b : ℕ} (hb : b ≤ m) (j : ℤ)
    {A : Point d → Point m} (hA : affine A) (O : Finset (Point d)) :
    ∑ x : Point b, testRank (m-b) (j-x.card) (cell hb (O.image A) x) ≤ testRank d j O := by
  apply (triangular hb j (O.image A)).trans
  unfold testRank
  split
  · exact le_rfl
  · exact rank_image hA O

end
end RM.FiberProduct
