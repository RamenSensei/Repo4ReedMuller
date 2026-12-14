import RM.FiberProduct
import RM.Geometry

/-! Ranks under shortening outside a prescribed set of labels. -/
namespace RM.FiberProduct
open Finset Pivotal History
noncomputable section

variable {m b r t : ℕ} {P : Point b → Prop} {x : Point b}

/-- Evaluation on a mask within one fiber, with all coordinates in D
constrained to zero. The codomain uses only the free variables. -/
def sliceMap (hb : b ≤ m) (x : Point b) (r : ℕ) (D : Finset (Point m))
    (T : Finset (Point (m-b))) :
    LinearMap.ker (test r D) →ₗ[Bit] (↥T → Bit) where
  toFun a y := eval a.val (join hb x y.val)
  map_add' a c := by
    funext y
    exact congrFun (map_add (evaluate m r) a.val c.val) (join hb x y.val)
  map_smul' k a := by
    funext y
    exact congrFun (map_smul (evaluate m r) k a.val) (join hb x y.val)

theorem sliceMap_rank (hb : b ≤ m) (x : Point b) (r : ℕ) (D : Finset (Point m))
    (T : Finset (Point (m-b))) :
    minorRank r D (T.image (join hb x)) =
      Module.finrank Bit (LinearMap.range (sliceMap hb x r D T)) := by
  let A := (test r (T.image (join hb x))).domRestrict (LinearMap.ker (test r D))
  let B := sliceMap hb x r D T
  have he : LinearMap.ker A = LinearMap.ker B := by
    ext a
    change a.val ∈ LinearMap.ker (test r (T.image (join hb x))) ↔ a ∈ LinearMap.ker B
    rw [mem_test_ker,LinearMap.mem_ker,funext_iff]
    constructor
    · exact fun h y => h _ (mem_image_of_mem _ y.property)
    · intro h z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact h ⟨y,hy⟩
  have ha := A.finrank_range_add_finrank_ker
  have hb' := B.finrank_range_add_finrank_ker
  rw [he] at ha
  rw [minorRank_eq]
  exact Nat.add_right_cancel (ha.trans hb'.symm)

theorem sliceMap_range (hb : b ≤ m) (x : Point b) (r : ℕ) (D : Finset (Point m))
    (hD : ∀ z, z ∈ D ↔ ¬P (front hb z)) (T : Finset (Point (m-b))) (g : ↥T → Bit) :
    g ∈ LinearMap.range (sliceMap hb x r D T) ↔
      ∃ u, slice hb P x r u ∧ (fun y : T => u y.val) = g := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨fun y => eval a.val (join hb x y),⟨eval a.val,mem_rm.mpr ⟨a.val,rfl⟩,
      fun z hz => mem_test_ker.mp a.property _ ((hD z).mpr hz),fun _ => rfl⟩,rfl⟩
  · rintro ⟨u,⟨w,hw,hz,he⟩,rfl⟩
    obtain ⟨a,rfl⟩ := mem_rm.mp hw
    exact ⟨⟨a,mem_test_ker.mpr fun z h => hz z ((hD z).mp h)⟩,funext fun y => he y.val⟩

/-- The order on the surviving fiber may be negative. -/
def testRank (d : ℕ) (j : ℤ) (T : Finset (Point d)) : ℕ :=
  if j < 0 then 0 else obsRank j.toNat T

theorem slice_rank (hb : b ≤ m) (ht : first P x t) (r : ℕ) (D : Finset (Point m))
    (hD : ∀ z, z ∈ D ↔ ¬P (front hb z)) (T : Finset (Point (m-b))) :
    minorRank r D (T.image (join hb x)) = testRank (m-b) ((r:ℤ)-t) T := by
  rw [sliceMap_rank,testRank]
  split
  next h =>
    apply Submodule.finrank_eq_zero.mpr
    apply eq_bot_iff.mpr
    intro g hg
    obtain ⟨u,hu,rfl⟩ := (sliceMap_range hb x r D hD T g).mp hg
    rw [(slice_low hb ht (show r < t by omega) u).mp hu]
    exact Submodule.zero_mem _
  next h =>
    have he : LinearMap.range (sliceMap hb x r D T) =
        LinearMap.range (test (r-t) T) := by
      ext g
      rw [sliceMap_range hb x r D hD]
      constructor
      · rintro ⟨u,hu,rfl⟩
        obtain ⟨a,rfl⟩ := mem_rm.mp ((slice_high hb ht (show t ≤ r by omega) u).mp hu)
        exact ⟨a,rfl⟩
      · rintro ⟨a,rfl⟩
        exact ⟨eval a,(slice_high hb ht (show t ≤ r by omega) _).mpr
          (mem_rm.mpr ⟨a,rfl⟩),rfl⟩
    rw [he,show ((r:ℤ)-t).toNat = r-t by omega]
    rfl

theorem full_rate (d : ℕ) (j : ℤ) :
    (testRank d j univ : ℝ) / N d = Overlap.rate d j := by
  unfold testRank
  split
  next h =>
    have hz : Overlap.ball j = fun _ => 0 := by
      funext i
      exact if_neg (by omega)
    rw [Overlap.rate,hz,Overlap.avg_const,Nat.cast_zero,zero_div]
  next h =>
    have he := rank_nullity j.toNat (univ : Finset (Point d))
    rw [full,add_zero] at he
    simpa only [he,Int.toNat_of_nonneg (le_of_not_gt h)] using
      (Overlap.code_rate d j.toNat).symm

end
end RM.FiberProduct
