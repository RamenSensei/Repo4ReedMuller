import RM.CutSmall
import RM.NoiseCov
import RM.ContactDeriv
import RM.Transitive

/-! Actual shortened and punctured RM codes. The sets are unions of
fibers. Masks throughout this file are subsets of the original cube. -/
namespace RM.Coarse
open Finset History Support Pivotal FiberProduct
noncomputable section

def Stable {m : ℕ} (b : ℕ) (X : Finset (Point m)) :=
  ∀ x y, (∀ j : Fin m, j.val < b → (j ∈ x ↔ j ∈ y)) → x ∈ X → y ∈ X

structure Piece (m b : ℕ) where
  r : ℕ
  hr : r < m
  Z : Finset (Point m)
  U : Finset (Point m)
  dis : Disjoint Z U
  zero : Stable b Z
  free : Stable b U

variable {m b : ℕ}
namespace Piece
variable (A : Piece m b)

def P := (A.Z ∪ A.U)ᶜ

theorem mem_P (x : Point m) : x ∈ A.P ↔ x ∉ A.Z ∧ x ∉ A.U := by
  simp [P]

def dual : Piece m b where
  r := m-1-A.r
  hr := by have := A.hr; omega
  Z := A.P
  U := A.U
  dis := disjoint_left.mpr fun x hx => ((A.mem_P x).mp hx).2
  zero := by
    intro x y he hx
    rw [mem_P] at hx ⊢
    have hh := fun j hj => (he j hj).symm
    exact ⟨fun h => hx.1 (A.zero y x hh h),fun h => hx.2 (A.free y x hh h)⟩
  free := A.free

@[simp] theorem dual_U : A.dual.U = A.U := rfl
@[simp] theorem dual_P : A.dual.P = A.Z := by
  ext x
  rw [mem_P,dual_U]
  change x ∉ A.P ∧ _ ↔ _
  rw [mem_P]
  have h := fun h : x ∈ A.Z => disjoint_left.mp A.dis h
  tauto

@[simp] theorem dual_dual : A.dual.dual = A := by
  have he : A.dual.dual.Z = A.Z := A.dual_P
  have hr : A.dual.dual.r = A.r := by
    change m - 1 - (m - 1 - A.r) = A.r
    have := A.hr
    omega
  have hu : A.dual.dual.U = A.U := rfl
  generalize A.dual.dual = B at *
  cases A
  cases B
  simp only at hr he hu
  subst_vars
  rfl

def shorten (T : Finset (Point m)) (ht : T ⊆ A.U) (hs : Stable b T) : Piece m b where
  r := A.r
  hr := A.hr
  Z := A.Z ∪ (A.U \ T)
  U := T
  dis := disjoint_union_left.mpr ⟨Disjoint.mono_right ht A.dis,sdiff_disjoint⟩
  zero := by
    intro x y he hx
    rcases mem_union.mp hx with h|h
    · exact mem_union_left _ (A.zero _ _ he h)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨A.free _ _ he (mem_sdiff.mp h).1,
        fun hy => (mem_sdiff.mp h).2 (hs y x (fun j hj => (he j hj).symm) hy)⟩)
  free := hs

def n : ℝ := A.U.card
def rank (O : Finset (Point m)) : ℝ := minorRank A.r A.Z O
def residualDim (O : Finset (Point m)) := A.rank A.U - A.rank O
def k (T : Finset (Point m)) := A.residualDim (A.U \ T)
def J (p : ℝ) := avg A.U p A.residualDim

theorem rank_diff (O : Finset (Point m)) :
    A.rank O = (obsRank A.r (A.Z ∪ O):ℝ) - obsRank A.r A.Z := by
  rw [rank,minorRank,Nat.cast_sub (rank_mono A.r subset_union_left)]

theorem rank_le {O T : Finset (Point m)} (h : O ⊆ T) : A.rank O ≤ A.rank T :=
  Nat.cast_le.mpr (minor_changes A.r A.Z h).1

theorem rank_change {O T : Finset (Point m)} (h : O ⊆ T) :
    A.rank T + O.card ≤ A.rank O + T.card := by
  unfold rank
  exact_mod_cast (minor_changes A.r A.Z h).2

theorem dual_rank {T : Finset (Point m)} (ht : T ⊆ A.U) :
    A.dual.rank T = T.card + A.rank (A.U \ T) - A.rank A.U := by
  have hc := (minor_changes A.r A.Z (show A.U \ T ⊆ A.U from sdiff_subset)).2
  have hh := card_sdiff_add_card_eq_card ht
  change (minorRank (m-1-A.r) A.P T : ℝ) = _
  rw [P,← FiberMinor.dual_drop A.hr _ _ _ ht A.dis,
    Nat.cast_sub (by omega),Nat.cast_add]
  rfl

theorem short_k {T : Finset (Point m)} (ht : T ⊆ A.U) (hs : Stable b T)
    {W : Finset (Point m)} (hw : W ⊆ T) :
    (A.shorten T ht hs).k W = A.k W := by
  have h₁ : (A.Z ∪ (A.U \ T)) ∪ T = A.Z ∪ A.U := by
    rw [union_assoc,sdiff_union_of_subset ht]
  have h₂ : (A.Z ∪ (A.U \ T)) ∪ (T \ W) = A.Z ∪ (A.U \ W) := by
    rw [union_assoc]
    congr 1
    ext x
    simp only [mem_sdiff,mem_union]
    have h := fun h : x ∈ T => ht h
    have h' := fun h : x ∈ W => hw h
    tauto
  simp only [k,residualDim,rank_diff,shorten,h₁,h₂]
  ring

theorem J_dual (p : ℝ) : A.dual.J (1-p) = A.J p - A.rank A.U + p*A.n := by
  rw [J,dual_U,← Mask.complement]
  have he : avg A.U p (fun O => A.dual.residualDim (A.U \ O)) =
      avg A.U p (fun O => (O.card:ℝ) - A.rank O) := by
    apply Mask.agree
    intro O ho
    rw [residualDim,dual_U,dual_rank _ (Subset.refl _),dual_rank _ sdiff_subset,
      Finset.sdiff_sdiff_eq_self ho,card_sdiff_of_subset ho,Nat.cast_sub (card_le_card ho),
      sdiff_self]
    have h₀ : A.rank ∅ = 0 := by simp [rank_diff]
    rw [show (⊥ : Finset (Point m)) = ∅ by rfl,h₀]
    ring
  have hsub (x y : Finset (Point m) → ℝ) : avg A.U p (fun O => x O-y O) =
      avg A.U p x - avg A.U p y := by simp only [avg,mul_sub,sum_sub_distrib]
  rw [he,hsub,Mask.card]
  unfold J residualDim n
  rw [hsub,Mask.total]
  ring

def Bound (p e : ℝ) : Prop :=
  ∃ T ⊆ A.U, A.J p ≤ A.k T - p*T.card + e*A.n

def CutFree (p : ℝ) : Prop := ∀ T ⊆ A.U, A.k T ≤ p*T.card

variable {p q e : ℝ}

theorem Bound.dual {A : Piece m b} (h : A.dual.Bound (1-p) e) : A.Bound p e := by
  obtain ⟨T,ht,hh⟩ := h
  refine ⟨A.U \ T,sdiff_subset,?_⟩
  have ht' : T ⊆ A.U := ht
  have he : A.dual.k T = (T.card:ℝ) - A.rank T := by
    rw [k,residualDim,dual_U,dual_rank _ (Subset.refl _),dual_rank _ sdiff_subset,
      Finset.sdiff_sdiff_eq_self ht',card_sdiff_of_subset ht',Nat.cast_sub (card_le_card ht'),
      show A.U \ A.U = ∅ from Finset.sdiff_self _,show A.rank ∅ = 0 by simp [rank_diff]]
    ring
  rw [A.J_dual,he] at hh
  rw [k,residualDim,Finset.sdiff_sdiff_eq_self ht',card_sdiff_of_subset ht',
    Nat.cast_sub (card_le_card ht')]
  unfold n at hh ⊢
  rw [dual_U] at hh
  linarith only [hh]

theorem CutFree.short {A : Piece m b} (h : A.CutFree p)
    {T : Finset (Point m)} (ht : T ⊆ A.U) (hs : Stable b T) :
    (A.shorten T ht hs).CutFree p :=
  fun W hw => (A.short_k ht hs hw).le.trans (h W (hw.trans ht))

theorem Bound.le {A : Piece m b} (h : A.Bound p e) (hf : A.CutFree p) :
    A.J p ≤ e*A.n := by
  obtain ⟨T,ht,hh⟩ := h
  linarith only [hh,hf T ht]

theorem nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) : 0 ≤ A.J p := by
  unfold J avg
  apply sum_nonneg
  intro O ho
  exact mul_nonneg (mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _))
    (sub_nonneg.mpr (A.rank_le (mem_powerset.mp ho)))

theorem decreases (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) : A.J q ≤ A.J p :=
  avg_anti _ hp hpq hq (fun _ _ h => sub_le_sub_left (A.rank_le h) _)

theorem lipschitz (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    A.J p ≤ A.J q + (q-p)*A.n := by
  have h := A.dual.decreases (sub_nonneg.mpr hq) (sub_le_sub_left hpq _) (sub_le_self 1 hp)
  rw [A.J_dual,A.J_dual] at h
  linarith only [h]

theorem empty (h : A.U = ∅) (p : ℝ) : A.J p = 0 := by
  simp [J,residualDim,h]

end Piece
end
end RM.Coarse
