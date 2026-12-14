import RM.Gain
import RM.Terminal

/-!
Independent thinning and the actual fiber ranks on the mixed minor.
-/
noncomputable section
namespace RM
open Finset

namespace Thinning

variable {E : Type} [DecidableEq E]

theorem avg_incr {j : E} {S : Finset E} (hj : j ∉ S) (p : ℝ) (f : Finset E → ℝ) :
    Support.avg (insert j S) p f = Support.avg S p f +
      p * Support.avg S p (fun O => f (insert j O) - f O) := by
  rw [Support.avg_insert hj]
  simp only [Support.avg,mul_sub,sum_sub_distrib]
  ring

theorem concave (S : Finset E) (f : Finset E → ℝ) (h0 : 0 ≤ f ∅)
    (h : ∀ i, Antitone (fun O => f (insert i O) - f O))
    {p y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    y * Support.avg S p f ≤ Support.avg S (p*y) f := by
  induction S using Finset.induction_on with
  | empty => simpa only [Support.avg_empty] using mul_le_of_le_one_left h0 hy'
  | @insert j S hj ih =>
    rw [avg_incr hj,avg_incr hj,mul_add]
    refine add_le_add ih ?_
    have h₁ := Support.avg_anti S (mul_nonneg hp hy) (mul_le_of_le_one_right hp hy') hp' (h j)
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp hy)]

theorem submodular (m r : ℕ) (i : Point m) :
    Antitone (fun O : Finset (Point m) => (obsRank r (insert i O):ℝ)-obsRank r O) := by
  intro S T h
  have he (O : Finset (Point m)) :
      (obsRank r (insert i O):ℝ)-obsRank r O =
      (defect r O:ℝ)-defect r (insert i O) := by
    have e1 : (obsRank r O:ℝ)+defect r O = K m r := by exact_mod_cast rank_nullity r O
    have e2 : (obsRank r (insert i O):ℝ)+defect r (insert i O) = K m r := by
      exact_mod_cast rank_nullity r (insert i O)
    linarith only [e1,e2]
  dsimp only
  rw [he,he]
  have hd := defect_loss r (subset_insert i T)
  have hc := card_insert_le i T
  have hs := defect_anti r (subset_insert i S)
  have hm : defect r T + defect r (insert i S) ≤ defect r S + defect r (insert i T) := by
    by_cases hlt : defect r (insert i T) < defect r T
    · have hlt' : LinearMap.ker (test r (insert i S)) < LinearMap.ker (test r S) := by
        apply lt_of_le_not_ge
        · exact fun a ha => mem_test_ker.mpr fun x hx => mem_test_ker.mp ha x (mem_insert_of_mem hx)
        · intro hn
          have hrev : LinearMap.ker (test r T) ≤ LinearMap.ker (test r (insert i T)) := by
            intro a ha
            apply mem_test_ker.mpr
            intro x hx
            rcases mem_insert.mp hx with hx|hx
            · have hS := hn (mem_test_ker.mpr (fun z hz => mem_test_ker.mp ha z (h hz)))
              exact mem_test_ker.mp hS x (mem_insert.mpr (.inl hx))
            · exact mem_test_ker.mp ha x hx
          exact (Nat.not_le_of_lt hlt) (Submodule.finrank_mono hrev)
      have hh : defect r (insert i S) < defect r S := Submodule.finrank_lt_finrank_of_lt hlt'
      omega
    · omega
  have hr : (defect r T:ℝ) + defect r (insert i S) ≤ (defect r S:ℝ) + defect r (insert i T) := by
    exact_mod_cast hm
  linarith only [hr]

theorem rank (m r : ℕ) {p y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    y * iid p (fun O : Finset (Point m) => (obsRank r O:ℝ)) ≤
      iid (p*y) (fun O : Finset (Point m) => (obsRank r O:ℝ)) := by
  simpa only [Support.avg,powerset_univ,card_univ,iid,mass] using
    concave univ (fun O : Finset (Point m) => (obsRank r O:ℝ))
      (Nat.cast_nonneg _) (submodular m r) hp hp' hy hy'

end Thinning


namespace History
variable {m r : ℕ}

def freeBits (m r : ℕ) := m - labelBits m r

def cellBits (m r : ℕ) := 7 * labelBits m r

/-- Independent expected rank per site in a cell. Negative degrees
give the zero code. -/
def cellRank (d : ℕ) (j : ℤ) (p : ℝ) :=
  if j < 0 then (0:ℝ)
  else iid p (fun O : Finset (Point d) => (obsRank j.toNat O:ℝ)) / N d

theorem cell_thin (d : ℕ) (j : ℤ) {p x y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) (hy' : y ≤ 1) :
    x/y * cellRank d j (p*y) ≤ cellRank d j (p*x) := by
  unfold cellRank
  split
  · simp
  · have hh := Thinning.rank d j.toNat (mul_nonneg hp hy.le)
      ((mul_le_of_le_one_right hp hy').trans hp') (div_nonneg hx hy.le)
      ((div_le_one hy).mpr hxy)
    rw [show p*y*(x/y)=p*x by field_simp] at hh
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hh (N_pos_cast d).le

/-- The selected fiber among the surviving points. -/
def Plan.fiber (a : Plan m r) (i : ℕ) : Finset (Point m) :=
  (a.live i).filter fun z => label r z = a.target i

/-- The dependency support T on the observed coordinates, detected by
whether removal changes the rank in the chosen orientation. -/
def Plan.dependencies (a : Plan m r) (i : ℕ) (O : Finset (Point m)) :=
  O.filter fun z => a.orientedRank i (O.erase z) = a.orientedRank i O

/-- Restrict the code supported on the fiber to a test set by first
imposing zero on every other surviving point. -/
def Plan.fiberRank (a : Plan m r) (i : ℕ) (O : Finset (Point m)) : ℕ :=
  let D := a.live i \ a.fiber i
  a.orientedRank i (D ∪ (O ∩ a.fiber i)) - a.orientedRank i D

def Plan.localRank (a : Plan m r) (i : ℕ) (p : ℝ) : ℝ :=
  iid p (fun O : Finset (a.live i) =>
    (a.fiberRank i (a.dependencies i
      (O.map (Function.Embedding.subtype (· ∈ a.live i)))) : ℝ)) / N (freeBits m r)

/-- Express the old labels as points on the b-dimensional label cube. -/
def Plan.outer (a : Plan m r) (j : ℕ) : Point (labelBits m r) :=
  univ.filter fun k => Fin.castLE a.bits k ∈ a.target j

/-- In the current orientation precisely the deletions of the same
orientation are punctures. All other deleted labels were shortened. -/
def Plan.outerLift (a : Plan m r) (i t : ℕ) : Prop :=
  ∃ g : Message (labelBits m r) t, eval g (a.outer i) ≠ 0 ∧
    ∀ z, eval g z ≠ 0 → z = a.outer i ∨ ∃ j < i, a.rev j = a.rev i ∧ z = a.outer j

def Plan.firstOrder (a : Plan m r) (i t : ℕ) : Prop :=
  a.outerLift i t ∧ (∀ j < t, ¬ a.outerLift i j) ∧ t ≤ labelBits m r

def Plan.order (a : Plan m r) (i t : ℕ) : ℤ :=
  (if a.rev i then (m:ℤ)-1-r else (r:ℤ)) - t

def Plan.startRate (a : Plan m r) (i : ℕ) : ℝ :=
  if a.rev i then 1 - rate m r else rate m r

def Plan.now (a : Plan m r) (i : ℕ) :=
  (a.state i).orient (a.rev i)

def Plan.after (a : Plan m r) (i : ℕ) :=
  (a.state (i+1)).orient (a.rev i)

def Plan.logOdds (a : Plan m r) (i : ℕ) (p : ℝ) :=
  (p - (a.now i).rate) / (a.state i).width

def y (m r i : ℕ) := (1+τ m r i)/2

theorem Plan.column_nonneg (a : Plan m r) (i : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ a.column i p := by
  unfold Plan.column iid
  apply sum_nonneg
  intro O _
  apply mul_nonneg (mass_nonneg hp.1 hp.2 O)
  dsimp only
  split <;> norm_num


end History
end RM
