import RM.Mask
import RM.Geometry
import RM.Projection
import RM.MarkBound

/-!
The dependency probability on a selected fiber of the actual mixed minor.
Within a fiber we translate the free variables. Translations preserve both
the shortened set and the live set. We then separate the indicator of
observation from the span test on the other columns.
-/
namespace RM.History
open Finset
open scoped symmDiff
noncomputable section

variable {m r : ℕ}

namespace Dependency

/-- Translation of an arbitrary observation mask. -/
def translate (z : Point m) (O : Finset (Point m)) :=
  O.image fun x => x ∆ z

theorem twice (z : Point m) (O : Finset (Point m)) :
    translate z (translate z O) = O := by
  simp [translate, image_image, Function.comp_def, symmDiff_symmDiff_cancel_right]

theorem injective (z : Point m) : Function.Injective (fun x : Point m => x ∆ z) :=
  Function.Involutive.injective (fun _ => symmDiff_symmDiff_cancel_right _ _)

/-- Pull translated evaluation vectors back along the permutation of the columns. -/
theorem rank_le (r : ℕ) (z : Point m) (O : Finset (Point m)) :
    obsRank r (translate z O) ≤ obsRank r O := by
  let e : ↥O → ↥(translate z O) := fun x => ⟨x.val ∆ z,mem_image_of_mem _ x.property⟩
  have he : Function.Surjective e := by
    intro x
    obtain ⟨y,hy,hy'⟩ := mem_image.mp x.property
    exact ⟨⟨y,hy⟩,Subtype.ext hy'⟩
  have ht (w : LinearMap.range (test r (translate z O))) :
      (fun x => w.val (e x)) ∈ LinearMap.range (test r O) := by
    obtain ⟨u,hu⟩ := w.property
    obtain ⟨v,hv⟩ := Pivotal.mem_rm.mp (Pivotal.rm_shift
      (Pivotal.mem_rm.mpr (show ∃ a : Message m r, eval a = eval u from ⟨u,rfl⟩)) z)
    refine ⟨v,?_⟩
    funext x
    exact (congrFun hv x.val).trans (congrFun hu (e x))
  let f : LinearMap.range (test r (translate z O)) →ₗ[Bit] LinearMap.range (test r O) :=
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

theorem rank (r : ℕ) (z : Point m) (O : Finset (Point m)) :
    obsRank r (translate z O) = obsRank r O := by
  apply le_antisymm (rank_le r z O)
  have h := rank_le r z (translate z O)
  rwa [twice] at h

theorem minor (r : ℕ) (z : Point m) (D O : Finset (Point m)) :
    minorRank r (translate z D) (translate z O) = minorRank r D O := by
  have h : translate z D ∪ translate z O = translate z (D ∪ O) := (image_union _ _).symm
  rw [minorRank, minorRank, h, rank, rank]

theorem label_fixed {x y : Point m} (h : label r x = label r y) (u : Point m) :
    label r (u ∆ (x ∆ y)) = label r u := by
  ext j
  by_cases hj : j.val < labelBits m r
  · have hh : j ∈ x ↔ j ∈ y := by
      simpa only [label,mem_filter,hj,and_true] using
        (show j ∈ label r x ↔ j ∈ label r y by rw [h])
    simp [label,hj,mem_symmDiff,hh]
  · simp [label,hj]

theorem fixed {z : Point m} {U : Finset (Point m)}
    (h : ∀ u, u ∆ z ∈ U ↔ u ∈ U) : translate z U = U := by
  ext u
  constructor
  · intro hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact (h v).mpr hv
  · exact fun hu => mem_image.mpr ⟨u ∆ z,(h u).mpr hu,symmDiff_symmDiff_cancel_right _ _⟩

theorem live (a : Plan m r) (i : ℕ) {x y : Point m} (h : label r x = label r y) :
    translate (x ∆ y) (a.live i) = a.live i := by
  apply fixed
  intro u
  simp only [Plan.live,mem_filter,mem_univ,label_fixed h]

theorem zeros (a : Plan m r) (i : ℕ) {x y : Point m} (h : label r x = label r y) :
    translate (x ∆ y) (a.zeros i) = a.zeros i := by
  apply fixed
  intro u
  simp only [Plan.zeros,mem_filter,mem_univ,label_fixed h]

/-- Rank invariance holds for either orientation and any mask. -/
theorem oriented (a : Plan m r) (i : ℕ) {x y : Point m} (h : label r x = label r y)
    (O : Finset (Point m)) :
    a.orientedRank i (translate (x ∆ y) O) = a.orientedRank i O := by
  have hc : (translate (x ∆ y) O).card = O.card := card_image_of_injective _ (injective _)
  have hm (S : Finset (Point m)) :
      minorRank r (a.zeros i) (translate (x ∆ y) S) = minorRank r (a.zeros i) S := by
    have hh := minor r (x ∆ y) (a.zeros i) S
    rwa [zeros a i h] at hh
  have hu : a.live i \ translate (x ∆ y) O = translate (x ∆ y) (a.live i \ O) := by
    have hh : translate (x ∆ y) (a.live i \ O) =
        translate (x ∆ y) (a.live i) \ translate (x ∆ y) O :=
      image_sdiff _ _ (injective _)
    rwa [live a i h, eq_comm] at hh
  simp only [Plan.orientedRank,hc,hu,hm]

def flag (a : Plan m r) (i : ℕ) (x : Point m) (O : Finset (Point m)) : ℝ :=
  if x ∈ a.dependencies i O then 1 else 0

theorem flag_translate (a : Plan m r) (i : ℕ) {x y : Point m} (h : label r x = label r y)
    (O : Finset (Point m)) :
    flag a i x O = flag a i y (translate (x ∆ y) O) := by
  let z := x ∆ y
  have he : x ∆ z = y := symmDiff_symmDiff_cancel_left _ _
  have hx : y ∈ translate z O ↔ x ∈ O := by
    constructor
    · intro hy
      obtain ⟨u,hu,hu'⟩ := mem_image.mp hy
      have hh : u = x := injective z (hu'.trans he.symm)
      rwa [← hh]
    · exact fun h' => mem_image.mpr ⟨x,h',he⟩
  have hd : (translate z O).erase y = translate z (O.erase x) := by
    have hh := image_erase (injective z) O x
    change translate z (O.erase x) = (translate z O).erase (x ∆ z) at hh
    rwa [he,eq_comm] at hh
  unfold z at hx hd
  simp only [flag,Plan.dependencies,mem_filter,hx,hd,oriented a i h]

/-- Every site of the selected fiber has the same dependency probability. -/
theorem equal_means (a : Plan m r) (i : ℕ) (p : ℝ) {x y : Point m}
    (h : label r x = label r y) :
    Support.avg (a.live i) p (flag a i x) = Support.avg (a.live i) p (flag a i y) := by
  let z := x ∆ y
  have ht (O : Finset (Point m)) (ho : O ∈ (a.live i).powerset) :
      translate z O ∈ (a.live i).powerset := by
    have hh : translate z O ⊆ translate z (a.live i) :=
      image_mono _ (mem_powerset.mp ho)
    exact mem_powerset.mpr (hh.trans (live a i h).le)
  unfold Support.avg
  refine sum_bij' (fun O _ => translate z O) (fun O _ => translate z O)
    ht ht (fun O _ => twice z O) (fun O _ => twice z O) ?_
  intro O _
  have hc : (translate z O).card = O.card := card_image_of_injective _ (injective _)
  rw [hc,flag_translate a i h O]

theorem sum_identity (a : Plan m r) (i : ℕ) (p : ℝ) :
    Support.avg (a.live i) p (fun O => ((a.dependencies i O ∩ a.fiber i).card : ℝ)) =
    ∑ x ∈ a.fiber i, Support.avg (a.live i) p (flag a i x) := by
  unfold Support.avg
  rw [sum_comm (s := a.fiber i)]
  refine sum_congr rfl fun O _ => ?_
  rw [← mul_sum]
  have he : (a.fiber i).filter (fun x => x ∈ a.dependencies i O) =
      a.dependencies i O ∩ a.fiber i := by ext; simp [and_comm]
  unfold flag
  rw [sum_boole,he]

/-- The test at a target column uses only the other observations. -/
theorem target (a : Plan m r) (i : ℕ) (hi : i < a.h) (p : ℝ) :
    Support.avg (a.live i) p (flag a i (a.target i)) = p * a.column i p := by
  let j := a.target i
  let f := fun O => if a.orientedRank i (insert j O) = a.orientedRank i O
       then (1:ℝ) else 0
  have he : flag a i j = fun O => if j ∈ O then f (O.erase j) else 0 := by
    funext O
    by_cases hj : j ∈ O
    · simp only [flag, Plan.dependencies, mem_filter, hj, true_and, if_true, f, insert_erase hj]
      have hh : a.orientedRank i (O.erase j) = a.orientedRank i O ↔
          a.orientedRank i O = a.orientedRank i (O.erase j) := eq_comm
      simp only [hh]
    · simp [flag, Plan.dependencies, hj]
  rw [he, Mask.present _ j (a.survives i hi), ← Mask.expect_map]
  rfl

end Dependency

/-- On the selected fiber the expected fraction of observed columns
participating in a dependency is p times the probability that the
canonical column is spanned by the other sampled columns. -/
theorem Plan.dependency_identity (a : Plan m r) (i : ℕ) (hi : i < a.h) (p : ℝ) :
    a.depFraction i p = p * a.column i p := by
  let f := fun O => ((a.dependencies i O ∩ a.fiber i).card : ℝ)
  have he (x : Point m) (hx : x ∈ a.fiber i) :
      Support.avg (a.live i) p (Dependency.flag a i x) = p * a.column i p := by
    have h : label r x = label r (a.target i) :=
      (mem_filter.mp hx).2.trans (a.canonical i hi).symm
    rw [Dependency.equal_means a i p h, Dependency.target a i hi]
  unfold Plan.depFraction
  rw [Mask.expect_map (a.live i) p f]
  unfold f
  rw [Dependency.sum_identity, sum_congr rfl he, sum_const, nsmul_eq_mul, a.card_fiber i hi]
  rw [div_eq_iff (N_pos_cast _).ne',mul_comm]

end
end RM.History
