import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Powerset

/-! A point is the support of a binary vector. The monomial indexed by I has
value 1 precisely when I is contained in the point. -/
namespace RM
open Finset Module
noncomputable section
abbrev Bit := ZMod 2
abbrev Point (m : ℕ) := Finset (Fin m)
abbrev Index (m r : ℕ) := {I : Point m // I.card ≤ r}
abbrev Message (m r : ℕ) := Index m r → Bit

def N (m : ℕ) := 2 ^ m
def K (m r : ℕ) := Fintype.card (Index m r)

theorem card_point (m : ℕ) : Fintype.card (Point m) = N m := by
  simp [Point, N]

theorem dim_formula (m r : ℕ) : K m r = ∑ j ∈ range (r+1), m.choose j := by
  classical
  unfold K Index
  rw [Fintype.card_subtype]
  let S := (univ : Finset (Point m)).filter fun I => I.card ≤ r
  have hc : Set.MapsTo Finset.card (↑S : Set (Point m)) (↑(range (r+1)) : Set ℕ) := by
    intro I h
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  change S.card = _
  rw [card_eq_sum_card_fiberwise hc]
  refine sum_congr rfl fun j hj => ?_
  have h : S.filter (fun I => I.card = j) = (univ : Point m).powersetCard j := by
    ext I
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    simp only [S, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun he => ⟨by rw [he]; exact hj', he⟩⟩
  rw [h, card_powersetCard, card_univ, Fintype.card_fin]

variable {m r : ℕ}

def eval (a : Message m r) (x : Point m) : Bit :=
  ∑ I : Index m r, if I.val ⊆ x then a I else 0

def test (r : ℕ) (O : Finset (Point m)) : Message m r →ₗ[Bit] (↥O → Bit) where
  toFun a x := eval a x.val
  map_add' a b := by
    funext x
    simp only [eval, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  map_smul' c a := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, eval, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp

theorem mem_test_ker {a : Message m r} {O : Finset (Point m)} :
    a ∈ LinearMap.ker (test r O) ↔ ∀ x ∈ O, eval a x = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  exact ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x.val x.property⟩

theorem coefficient_witness {a : Message m r} (ha : a ≠ 0) :
    ∃ x : Point m, x.card ≤ r ∧ eval a x ≠ 0 := by
  classical
  let S := (univ : Finset (Index m r)).filter fun I => a I ≠ 0
  have hS : S.Nonempty := by
    by_contra ht
    apply ha
    funext i
    by_contra h
    exact ht ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun I => I.val.card) hS
  refine ⟨i.val, i.property, ?_⟩
  unfold eval
  rw [sum_eq_single i]
  · simpa using (mem_filter.mp hi).2
  · intro j _ hji
    split
    next hj =>
      by_contra hn
      have h := hmin j (mem_filter.mpr ⟨mem_univ _, hn⟩)
      exact hji (Subtype.ext (eq_of_subset_of_card_le hj h))
    next => rfl
  · simp

def defect (r : ℕ) (O : Finset (Point m)) := finrank Bit (LinearMap.ker (test r O))
def obsRank (r : ℕ) (O : Finset (Point m)) := finrank Bit (LinearMap.range (test r O))

theorem rank_nullity (r : ℕ) (O : Finset (Point m)) :
    obsRank r O + defect r O = K m r := by
  rw [obsRank, defect, LinearMap.finrank_range_add_finrank_ker, finrank_pi]
  rfl

theorem defect_zero_iff (r : ℕ) (O : Finset (Point m)) :
    defect r O = 0 ↔ Function.Injective (test r O) := by
  rw [defect, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]

theorem ambiguity (r : ℕ) (O : Finset (Point m)) :
    0 < defect r O ↔ ∃ a : Message m r, a ≠ 0 ∧ ∀ x ∈ O, eval a x = 0 := by
  rw [Nat.pos_iff_ne_zero, defect, Ne, Submodule.finrank_eq_zero]
  constructor
  · intro h
    by_contra he
    apply h
    refine le_bot_iff.mp ?_
    intro a ha
    exact (Submodule.mem_bot Bit).mpr (by
      by_contra hn
      exact he ⟨a,hn,mem_test_ker.mp ha⟩)
  · rintro ⟨a, ha, ho⟩ hz
    have h := mem_test_ker.mpr ho
    rw [hz] at h
    exact ha ((Submodule.mem_bot Bit).mp h)

theorem interpolates (r : ℕ) (O : Finset (Point m))
    (hO : ∀ x : Point m, x.card ≤ r → x ∈ O) : defect r O = 0 := by
  by_contra hn
  obtain ⟨a,ha,ho⟩ := (ambiguity r O).mp (Nat.pos_of_ne_zero hn)
  obtain ⟨x,hx,h⟩ := coefficient_witness ha
  exact h (ho x (hO x hx))

theorem full (m r : ℕ) : defect r (univ : Finset (Point m)) = 0 :=
  interpolates r _ fun x _ => mem_univ x

theorem rank_le_size (r : ℕ) (O : Finset (Point m)) : obsRank r O ≤ O.card := by
  simpa only [obsRank, finrank_pi, Fintype.card_coe] using (LinearMap.range (test r O)).finrank_le

theorem K_le_N (m r : ℕ) : K m r ≤ N m := by
  have h := rank_nullity r (univ : Finset (Point m))
  rw [full, add_zero] at h
  rw [← h, ← card_point, ← card_univ]
  exact rank_le_size _ _

theorem defect_anti (r : ℕ) : Antitone (defect (m := m) r) := by
  intro S T h
  apply Submodule.finrank_mono
  intro a ha
  exact mem_test_ker.mpr fun x hx => mem_test_ker.mp ha x (h hx)

theorem defect_loss (r : ℕ) {S T : Finset (Point m)} (h : S ⊆ T) :
    defect r S ≤ defect r T + (T.card - S.card) := by
  let A := LinearMap.ker (test r S)
  let B := LinearMap.ker (test r (T \ S))
  have hi : A ⊓ B = LinearMap.ker (test r T) := by
    ext a
    simp only [A, B, Submodule.mem_inf, mem_test_ker]
    constructor
    · rintro ⟨hs,ht⟩ x hx
      by_cases hh : x ∈ S
      · exact hs x hh
      · exact ht x (mem_sdiff.mpr ⟨hx,hh⟩)
    · exact fun ht => ⟨fun x hx => ht x (h hx), fun x hx => ht x (mem_sdiff.mp hx).1⟩
  have hh := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hi] at hh
  have hb := (A ⊔ B).finrank_le
  rw [finrank_pi] at hb
  have hc := rank_nullity r (T \ S)
  have hd := rank_le_size r (T \ S)
  rw [card_sdiff_of_subset h] at hd
  change finrank Bit A ≤ finrank Bit (LinearMap.ker (test r T)) + _
  change obsRank r (T \ S) + finrank Bit B = Fintype.card (Index m r) at hc
  omega

theorem defect_bounds (r : ℕ) (S : Finset (Point m)) :
    defect r S ≤ K m r ∧ defect r S ≤ N m - S.card := by
  have h := defect_loss r (subset_univ S)
  rw [full, zero_add, card_univ, card_point] at h
  exact ⟨by have := rank_nullity r S; omega, h⟩

end
end RM
