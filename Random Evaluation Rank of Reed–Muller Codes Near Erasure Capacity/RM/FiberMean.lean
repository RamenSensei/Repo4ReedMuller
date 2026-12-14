import RM.FiberSites
import RM.Mask

/-!
Product sampling on the graph of a shear and the exact sum of
independent rank expectations over the cells.
-/
namespace RM
open Finset
noncomputable section

namespace FiberProduct
open History

variable {E F : Type} [Fintype F] [DecidableEq E] [DecidableEq F]

def pullMask (e : F → E) (O : Finset E) :=
  univ.filter fun y => e y ∈ O

theorem pullMask_insert {e : F → E} (he : Function.Injective e) (x : F) (O : Finset E) :
    pullMask e (insert (e x) O) = insert x (pullMask e O) := by
  ext y
  simp [pullMask,he.eq_iff]

theorem pull_average {e : F → E} (he : Function.Injective e) (T : Finset F)
    (p : ℝ) (f : Finset F → ℝ) :
    Support.avg (T.image e) p (fun O => f (pullMask e O)) = Support.avg T p f := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp [pullMask]
  | @insert x T hx ih =>
    have hn : e x ∉ T.image e := by
      intro h
      obtain ⟨y,hy,hy'⟩ := mem_image.mp h
      exact hx (he hy' ▸ hy)
    rw [image_insert,Support.avg_insert hn,Support.avg_insert hx]
    simp only [pullMask_insert he]
    rw [ih,ih (fun O => f (insert x O))]

theorem pull_iid {e : F → E} (he : Function.Injective e) (S : Finset E)
    (hs : ∀ x, e x ∈ S) (p : ℝ) (f : Finset F → ℝ) :
    Support.avg S p (fun O => f (pullMask e O)) = iid p f := by
  let T := univ.image e
  have ht : T ⊆ S := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact hs _
  have hm (O : Finset E) : pullMask e (O ∩ T) = pullMask e O := by
    ext x
    have hh : e x ∈ T := mem_image_of_mem _ (mem_univ _)
    simp [pullMask,hh]
  calc
    _ = Support.avg S p (fun O => f (pullMask e (O ∩ T))) := by simp only [hm]
    _ = Support.avg T p (fun O => f (pullMask e O)) :=
      Mask.keep _ _ ht p (fun O => f (pullMask e O))
    _ = Support.avg univ p f := pull_average he _ _ _
    _ = _ := by simp only [Support.avg,powerset_univ,card_univ,iid,mass]

theorem independent_test (d : ℕ) (j : ℤ) (c : ℝ) :
    iid c (fun O : Finset (Point d) => (testRank d j O : ℝ)) = N d * cellRank d j c := by
  unfold cellRank testRank
  by_cases hj : j < 0
  · simp [hj,iid]
  · simp only [if_neg hj,mul_div_cancel₀ _ (N_pos_cast _).ne']

theorem independent_sum {d u : ℕ} (hu : u ≤ d) (j : ℤ) (c : ℝ) :
    (∑ v : Point u, iid c (fun O : Finset (Point (d-u)) =>
       (testRank (d-u) (j-v.card) O : ℝ))) =
      (N d : ℝ) * Overlap.avg (1/2) u (fun k => cellRank (d-u) (j-k) c) := by
  have he := Overlap.fair_powerset (univ : Finset (Fin u))
    (fun k => cellRank (d-u) (j-k) c)
  rw [card_univ,Fintype.card_fin,powerset_univ] at he
  have hn : (N d:ℝ) = N (d-u) * (2:ℝ)^u := by
    unfold N
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_add,Nat.sub_add_cancel hu]
  simp only [independent_test,← mul_sum,he,hn]
  rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]

end FiberProduct

namespace History
open FiberProduct

variable {m r u : ℕ}

/-- Unnormalized sum of cell ranks for one fixed shear. -/
def Plan.shearSum (a : Plan m r) (i t : ℕ) (hu : u ≤ freeBits m r)
    (A : Mat u (freeBits m r-u)) (O : Finset (Point m)) : ℝ :=
  ∑ v : Point u, (testRank (freeBits m r-u) (a.order i t-v.card)
        (a.testCell i hu A O v) : ℝ)

theorem Plan.shearSum_avg (a : Plan m r) (i t : ℕ) (hi : i < a.h) (hu : u ≤ freeBits m r)
    (A : Mat u (freeBits m r-u)) (c : ℝ) :
    Support.avg (a.fiber i) c (a.shearSum i t hu A) =
      (N (freeBits m r) : ℝ) * Overlap.avg (1/2) u
        (fun k => cellRank (freeBits m r-u) (a.order i t-k) c) := by
  rw [← independent_sum hu]
  unfold Plan.shearSum Support.avg
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  exact pull_iid (a.cellSite_injective i hu A v) (a.fiber i)
    (a.cellSite_fiber i hi hu A v) c
    (fun O => (testRank (freeBits m r-u) (a.order i t-v.card) O : ℝ))

end History
end
end RM
