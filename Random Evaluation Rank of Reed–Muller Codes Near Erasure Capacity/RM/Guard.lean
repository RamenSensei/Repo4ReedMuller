import RM.ContactGrowth
import RM.ContactHorizon

/-! A deterministic selection rule for punctures. A single extremal set
contains every choice which could spoil the small-support bound.
This bypasses enumeration of low-weight words. -/
namespace RM.History.Guard
open Finset
noncomputable section
variable {b : ℕ}

def dim (j : ℕ) (D : Finset (Point b)) := defect j Dᶜ

theorem mono (j : ℕ) : Monotone (dim (b:=b) j) :=
  fun _ _ h => defect_anti j (compl_le_compl h)

theorem supermod (j : ℕ) (X Y : Finset (Point b)) :
    dim j X + dim j Y ≤ dim j (X ∩ Y) + dim j (X ∪ Y) := by
  have hh := rank_submod b j Xᶜ Yᶜ
  have hx := rank_nullity j Xᶜ
  have hy := rank_nullity j Yᶜ
  have ha := rank_nullity j (Xᶜ ∩ Yᶜ)
  have hc := rank_nullity j (Xᶜ ∪ Yᶜ)
  unfold dim
  rw [show (X ∩ Y)ᶜ = Xᶜ ∪ Yᶜ from compl_inf,
      show (X ∪ Y)ᶜ = Xᶜ ∩ Yᶜ from compl_sup]
  omega

/-- U is a real cardinality cutoff. D consists of all deleted labels. -/
def Safe (j : ℕ) (c U : ℝ) (D : Finset (Point b)) : Prop :=
  ∀ Z : Finset (Point b), (Z.card : ℝ) ≤ U → (dim j (D ∪ Z) : ℝ) ≤ c * Z.card

def Sparse (b j : ℕ) (c U : ℝ) : Prop :=
  ∀ Z : Finset (Point b), (Z.card : ℝ) ≤ 4*U → (dim j Z : ℝ) ≤ c/4 * Z.card

variable {j : ℕ} {c U : ℝ} {D W Z : Finset (Point b)}

theorem Sparse.start (hs : Sparse b j c U) (hc : 0 < c) (hu : 0 ≤ U) :
    Safe j c U (∅ : Finset (Point b)) := by
  intro Z hz
  rw [empty_union]
  exact (hs Z (by linarith only [hu,hz])).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hc]) (Nat.cast_nonneg _))

private theorem increase {n w v : ℕ} (hc : 0 < c) (hc' : c ≤ 1)
    (h : (w:ℝ) + c*n < v) : (w:ℝ) + c/2*((n:ℝ)+1) ≤ v := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero,mul_zero,add_zero] at h
    have hh : w < v := by exact_mod_cast h
    have hh' : (w:ℝ)+1 ≤ v := by exact_mod_cast hh
    rw [Nat.cast_zero]
    linarith only [hh',hc']
  · have hh : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    linarith only [h,mul_le_mul_of_nonneg_left hh hc.le]

theorem Safe.enlarge (h : Safe j c U D) (hc : 0 < c) (hc' : c ≤ 1)
    (hw : c/2 * W.card ≤ (dim j (D ∪ W) : ℝ)) (hz : (Z.card:ℝ) ≤ U)
    {x : Point b} (hx : x ∉ W)
    (hb : c * Z.card < (dim j (insert x D ∪ Z) : ℝ)) :
    c/2 * (insert x (W ∪ Z)).card ≤ (dim j (D ∪ insert x (W ∪ Z)) : ℝ) := by
  have ha : (D ∪ W) ∩ (insert x D ∪ Z) = D ∪ (W ∩ Z) := by
    ext y
    by_cases hy : y = x
    · simp [hy,hx]
    · simp only [mem_union,mem_insert,mem_inter,hy]
      tauto
  have he : (D ∪ W) ∪ (insert x D ∪ Z) = D ∪ insert x (W ∪ Z) := by
    ext y
    simp only [mem_union,mem_insert]
    tauto
  have hh := supermod j (D ∪ W) (insert x D ∪ Z)
  rw [ha,he] at hh
  have hh' : (dim j (D ∪ W):ℝ) + dim j (insert x D ∪ Z) ≤
      dim j (D ∪ (W ∩ Z)) + (dim j (D ∪ insert x (W ∪ Z)):ℝ) := by exact_mod_cast hh
  have ht := h (W ∩ Z) ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hz)
  have hcard : ((Z \ W).card:ℝ) + (W ∩ Z).card = Z.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter Z W
  have hf : (dim j (D ∪ W):ℝ) + c*(Z \ W).card < dim j (D ∪ insert x (W ∪ Z)) := by
    linarith only [hh',hb,ht,congrArg (fun y : ℝ => c*y) hcard]
  have hnew := increase hc hc' hf
  have hu : ((insert x (W ∪ Z)).card:ℝ) ≤ W.card + ((Z \ W).card:ℝ) + 1 := by
    have h₁ := card_insert_le x (W ∪ Z)
    have h₂ : (W ∪ Z).card = W.card + (Z \ W).card := by
      have hc₁ := card_union_add_card_inter W Z
      have hc₂ := card_sdiff_add_card_inter Z W
      rw [inter_comm Z W] at hc₂
      omega
    rw [h₂] at h₁
    exact_mod_cast h₁
  linarith only [hw,hnew,mul_le_mul_of_nonneg_left hu hc.le]

/-- Every deletion outside a single set of size at most |D| preserves
the inequality for all small sets simultaneously. -/
theorem Safe.avoid (h : Safe j c U D) (hs : Sparse b j c U)
    (hc : 0 < c) (hc' : c ≤ 1) (hu : 1 ≤ U) (hd : (D.card:ℝ) ≤ U) :
    ∃ W : Finset (Point b), W.card ≤ D.card ∧ ∀ x ∉ W, Safe j c U (insert x D) := by
  let R (X : Finset (Point b)) :=
    (X.card:ℝ) ≤ 3*U ∧ c/2 * X.card ≤ (dim j (D ∪ X):ℝ)
  let A := univ.filter R
  have ha : (∅ : Finset (Point b)) ∈ A := mem_filter.mpr
    ⟨mem_univ _,by simp [R]; linarith⟩
  obtain ⟨W,hw,hmax⟩ := exists_max_image A Finset.card ⟨∅,ha⟩
  obtain ⟨hw₁,hw₂⟩ := (mem_filter.mp hw).2
  have hcard : ((D ∪ W).card:ℝ) ≤ D.card + (W.card:ℝ) := by
    exact_mod_cast card_union_le D W
  have hsmall := hs (D ∪ W) (by linarith only [hcard,hd,hw₁])
  have hw' : (W.card:ℝ) ≤ D.card := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hw₂,hsmall,mul_le_mul_of_nonneg_left hcard hc.le]
  refine ⟨W,Nat.cast_le.mp hw',?_⟩
  intro x hx Z hz
  by_contra! hbad
  have hc₁ : ((insert x (W ∪ Z)).card:ℝ) ≤ W.card + (Z.card:ℝ) + 1 := by
    exact_mod_cast (card_insert_le x (W ∪ Z)).trans (Nat.add_le_add_right (card_union_le W Z) 1)
  have hc₂ := hmax (insert x (W ∪ Z)) (mem_filter.mpr
    ⟨mem_univ _,by linarith only [hc₁,hz,hw',hd,hu],h.enlarge hc hc' hw₂ hz hx hbad⟩)
  have hlt : W ⊂ insert x (W ∪ Z) := by
    refine ⟨subset_union_left.trans (subset_insert _ _),fun h' => hx (h' (mem_insert_self _ _))⟩
  exact (not_lt.mpr hc₂) (card_lt_card hlt)

end
end RM.History.Guard
