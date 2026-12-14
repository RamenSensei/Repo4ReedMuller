import RM.FiberMinor
import RM.FiberShear

/-!
Site coordinates for the graph partition of a selected fiber. The
variables u and d are the number of cell-label bits and the number
of free bits. All masks in the rank comparison are masks of actual
columns of the original evaluation matrix.
-/
namespace RM.History
open Finset FiberProduct
noncomputable section

variable {m r u : ℕ}

/-- A cell label v and an in-cell index y name one original site. -/
def Plan.cellSite (a : Plan m r) (i : ℕ) (hu : u ≤ freeBits m r)
    (A : Mat u (freeBits m r-u)) (v : Point u) (y : Point (freeBits m r-u)) : Point m :=
  join a.bits (a.outer i) (shear hu A (join hu v y))

/-- The cell containing an original site in the selected fiber. -/
def slot (hu : u ≤ freeBits m r) (A : Mat u (freeBits m r-u)) (x : Point m) : Point u :=
  shearLabel hu A (back (labelBits m r) x)

/-- A shear fixes the in-cell index. -/
def position (r u : ℕ) (x : Point m) : Point (freeBits m r-u) :=
  back u (back (labelBits m r) x)

theorem Plan.cellSite_fiber (a : Plan m r) (i : ℕ) (hi : i < a.h) (hu : u ≤ freeBits m r)
    (A : Mat u (freeBits m r-u)) (v : Point u) (y : Point (freeBits m r-u)) :
    a.cellSite i hu A v y ∈ a.fiber i := by
  rw [a.mem_fiber_iff i hi,← a.front_iff i hi]
  exact front_join _ _ _

theorem Plan.cellSite_slot (a : Plan m r) (i : ℕ) (hu : u ≤ freeBits m r)
    (A : Mat u (freeBits m r-u)) (v : Point u) (y : Point (freeBits m r-u)) :
    slot hu A (a.cellSite i hu A v y) = v := by
  unfold slot Plan.cellSite
  erw [back_join,← front_shear,shear_involutive hu A _,front_join]

theorem Plan.cellSite_position (a : Plan m r) (i : ℕ) (hu : u ≤ freeBits m r)
    (A : Mat u (freeBits m r-u)) (v : Point u) (y : Point (freeBits m r-u)) :
    position r u (a.cellSite i hu A v y) = y := by
  unfold position Plan.cellSite
  erw [back_join,back_shear,back_join]

theorem Plan.slot_position_site (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (hu : u ≤ freeBits m r) (A : Mat u (freeBits m r-u)) {x : Point m}
    (hx : x ∈ a.fiber i) :
    a.cellSite i hu A (slot hu A x) (position r u x) = x := by
  have he := (a.front_iff i hi x).mpr ((a.mem_fiber_iff i hi x).mp hx)
  change join a.bits (a.outer i) (shear hu A (shear hu A (back (labelBits m r) x))) = x
  erw [shear_involutive hu A _,← he,join_proj]

theorem Plan.cellSite_injective (a : Plan m r) (i : ℕ) (hu : u ≤ freeBits m r)
    (A : Mat u (freeBits m r-u)) (v : Point u) : Function.Injective (a.cellSite i hu A v) :=
  Function.LeftInverse.injective (g := position r u) (a.cellSite_position i hu A v)

theorem Plan.fiber_sum {T : Type} [AddCommMonoid T] (a : Plan m r) (i : ℕ)
    (hi : i < a.h) (hu : u ≤ freeBits m r) (A : Mat u (freeBits m r-u)) (g : Point m → T) :
    ∑ v : Point u, ∑ y : Point (freeBits m r-u), g (a.cellSite i hu A v y) =
      ∑ x ∈ a.fiber i, g x := by
  let f := fun z : Point u × Point (freeBits m r-u) => a.cellSite i hu A z.1 z.2
  rw [← Fintype.sum_prod_type (fun z => g (f z))]
  refine sum_bij' (fun z _ => f z) (fun x _ => (slot hu A x,position r u x))
    (fun z _ => a.cellSite_fiber i hi hu A _ _) (fun _ _ => mem_univ _) ?_
    (fun _ hx => a.slot_position_site i hi hu A hx) (fun _ _ => rfl)
  intro z _
  exact Prod.ext (a.cellSite_slot i hu A _ _) (a.cellSite_position i hu A _ _)

theorem Plan.back_injOn (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    Set.InjOn (back (labelBits m r)) (↑(a.fiber i) : Set (Point m)) := by
  intro x hx y hy he
  have hf (z : Point m) (hz : z ∈ a.fiber i) : front a.bits z = a.outer i :=
    (a.front_iff i hi z).mpr ((a.mem_fiber_iff i hi z).mp hz)
  calc
    x = join a.bits (front a.bits x) (back (labelBits m r) x) := (join_proj _ _).symm
    _ = y := by rw [he,hf x hx,← hf y hy,join_proj]

/-- Joint-cell probability for arbitrary distinct original sites on the
chosen fiber under a uniform random binary matrix. -/
theorem Plan.slot_collision (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (hu : u ≤ freeBits m r) {x y : Point m} (hx : x ∈ a.fiber i)
    (hy : y ∈ a.fiber i) (hne : x ≠ y) :
    ((univ.filter fun A : Mat u (freeBits m r-u) => slot hu A x = slot hu A y).card : ℝ) /
      Fintype.card (Mat u (freeBits m r-u)) ≤ 1 / (N u : ℝ) :=
  collision_prob hu _ _ (fun h => hne (a.back_injOn i hi hx hy h))

/-- The mask on the chosen cell, indexed by its graph parameter y. -/
def Plan.testCell (a : Plan m r) (i : ℕ) (hu : u ≤ freeBits m r)
    (A : Mat u (freeBits m r-u)) (O : Finset (Point m)) (v : Point u) :=
  univ.filter fun y => a.cellSite i hu A v y ∈ O

theorem Plan.testCell_graph (a : Plan m r) (i : ℕ) (hi : i < a.h) (hu : u ≤ freeBits m r)
    (A : Mat u (freeBits m r-u)) (O : Finset (Point m)) (v : Point u) :
    a.testCell i hu A O v = graphCell hu A (a.freeMask i O) v := by
  ext y
  simp only [Plan.testCell,mem_filter,mem_univ,true_and]
  erw [graphCell_iff hu A (a.freeMask i O) v y]
  constructor
  · intro h
    exact mem_image.mpr ⟨_,mem_inter.mpr ⟨h,a.cellSite_fiber i hi hu A _ _⟩,back_join _ _ _⟩
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    have hl := (a.front_iff i hi x).mpr ((a.mem_fiber_iff i hi _).mp (mem_inter.mp hx).2)
    have h' : x = a.cellSite i hu A v y := by
      unfold Plan.cellSite
      erw [← hl,← he,join_proj]
    exact h' ▸ (mem_inter.mp hx).1

/-- Per-mask triangular lower bound for every binary shear. -/
theorem Plan.triangular (a : Plan m r) (i : ℕ) (hi : i < a.h) (hr : r < m)
    {t : ℕ} (ht : a.firstOrder i t) (hu : u ≤ freeBits m r)
    (A : Mat u (freeBits m r-u)) (O : Finset (Point m)) :
    ∑ v : Point u, testRank (freeBits m r-u) (a.order i t-v.card)
        (a.testCell i hu A O v) ≤ a.fiberRank i O := by
  simp only [a.testCell_graph i hi,a.fiberRank_eq i hi hr ht]
  exact graphCell_triangular _ _ _ _

end
end RM.History
