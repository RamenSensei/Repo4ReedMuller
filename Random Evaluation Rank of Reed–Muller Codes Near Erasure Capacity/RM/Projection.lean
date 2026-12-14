import RM.CellRank
import RM.Terminal

/-!
A deterministic puncturing estimate for every mask of the actual mixed
minor. We use submodularity on the numerator ranks, so both orientations
can be treated without assuming independence on the dependency support.
-/
namespace RM.History
open Finset
noncomputable section

def RankSubmod {E : Type} [DecidableEq E] (k : Finset E → ℕ) : Prop :=
  ∀ S T, k (S ∩ T) + k (S ∪ T) ≤ k S + k T

variable {m r : ℕ}

theorem rank_mono (r : ℕ) : Monotone (obsRank (m:=m) r) := by
  intro S T h
  have h1 := rank_nullity r S
  have h2 := rank_nullity r T
  have h3 := defect_anti r h
  omega

theorem rank_submod (m r : ℕ) : RankSubmod (obsRank (m:=m) r) := by
  intro S T
  let V := LinearMap.ker (test r S)
  let W := LinearMap.ker (test r T)
  have he : V ⊓ W = LinearMap.ker (test r (S ∪ T)) := by
    ext a
    simp only [V, W, Submodule.mem_inf, mem_test_ker]
    constructor
    · exact fun h x hx => (mem_union.mp hx).elim (h.1 x) (h.2 x)
    · exact fun h => ⟨fun x hx => h _ (mem_union_left _ hx), fun x hx => h _ (mem_union_right _ hx)⟩
  have hs : V ⊔ W ≤ LinearMap.ker (test r (S ∩ T)) := by
    exact sup_le
      (fun a ha => mem_test_ker.mpr fun x hx => mem_test_ker.mp ha x (mem_inter.mp hx).1)
      (fun a ha => mem_test_ker.mpr fun x hx => mem_test_ker.mp ha x (mem_inter.mp hx).2)
  have h := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [he] at h
  change Module.finrank Bit ↥(V ⊔ W) + defect r (S ∪ T) = defect r S + defect r T at h
  have hu : Module.finrank Bit ↥(V ⊔ W) ≤ defect r (S ∩ T) := Submodule.finrank_mono hs
  have h1 := rank_nullity r S
  have h2 := rank_nullity r T
  have h3 := rank_nullity r (S ∩ T)
  have h4 := rank_nullity r (S ∪ T)
  omega

theorem minor_submod (r : ℕ) (D : Finset (Point m)) : RankSubmod (minorRank r D) := by
  intro S T
  have h := rank_submod m r (D ∪ S) (D ∪ T)
  have hi : (D ∪ S) ∩ (D ∪ T) = D ∪ (S ∩ T) := by
    ext x
    by_cases hx : x ∈ D <;> simp [hx]
  have hu : (D ∪ S) ∪ (D ∪ T) = D ∪ (S ∪ T) := by
    ext x
    by_cases hx : x ∈ D <;> simp [hx]
  rw [hi, hu] at h
  have hS := rank_mono r (show D ⊆ D ∪ S from subset_union_left)
  have hT := rank_mono r (show D ⊆ D ∪ T from subset_union_left)
  have hi' := rank_mono r (show D ⊆ D ∪ (S ∩ T) from subset_union_left)
  have hu' := rank_mono r (show D ⊆ D ∪ (S ∪ T) from subset_union_left)
  unfold minorRank
  omega

private theorem dual_nonneg (r : ℕ) (D U O : Finset (Point m)) :
    minorRank r D U ≤ O.card + minorRank r D (U \ O) := by
  have h := (minor_changes r D (show U \ O ⊆ U from sdiff_subset)).2
  have hc : U.card ≤ (U \ O).card + O.card := by
    have hu : U ⊆ (U \ O) ∪ O := by
      intro x hx
      by_cases h : x ∈ O
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    exact (card_le_card hu).trans (card_union_le _ _)
  omega

theorem Plan.oriented_mono (a : Plan m r) (i : ℕ) : Monotone (a.orientedRank i) := by
  intro S T h
  let U := a.live i
  let D := a.zeros i
  unfold Plan.orientedRank
  cases a.rev i
  · exact (minor_changes r D h).1
  · change S.card + minorRank r D (U \ S) - minorRank r D U ≤
      T.card + minorRank r D (U \ T) - minorRank r D U
    have hh : U \ T ⊆ U \ S := fun x hx =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun hs => (mem_sdiff.mp hx).2 (h hs)⟩
    have hd := (minor_changes r D hh).2
    have hc : (U \ S).card + S.card ≤ (U \ T).card + T.card := by
      rw [card_sdiff_add_card, card_sdiff_add_card]
      exact card_le_card (union_subset_union_right h)
    omega

theorem Plan.oriented_submod (a : Plan m r) (i : ℕ) : RankSubmod (a.orientedRank i) := by
  intro S T
  let U := a.live i
  let D := a.zeros i
  unfold Plan.orientedRank
  cases a.rev i
  · exact minor_submod r D S T
  · simp only [if_true]
    have hi : (U \ S) ∩ (U \ T) = U \ (S ∪ T) := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx]
    have hu : (U \ S) ∪ (U \ T) = U \ (S ∩ T) := by
      ext x
      by_cases hx : x ∈ U <;> by_cases hy : x ∈ S <;> simp [hx,hy]
    have hs := minor_submod r D (U \ S) (U \ T)
    rw [hi, hu] at hs
    have h1 := dual_nonneg r D U (S ∩ T)
    have h2 := dual_nonneg r D U (S ∪ T)
    have hc := card_union_add_card_inter S T
    dsimp [D,U] at *
    omega

variable {E : Type} [DecidableEq E]

/-- Every point of P is a coloop of the restriction to O.
Deleting all of P costs at least the sum of their individual costs. -/
theorem coloop_drop {k : Finset E → ℕ} (h : RankSubmod k) (O P : Finset E)
    (hP : P ⊆ O) (hc : ∀ x ∈ P, k (O.erase x) < k O) :
    k (O \ P) + P.card ≤ k O := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have hsub := (insert_subset_iff.mp hP).2
    have hxo := (insert_subset_iff.mp hP).1
    have hp := ih hsub (fun y hy => hc y (mem_insert_of_mem hy))
    have hxk := hc x (mem_insert_self _ _)
    have hs := h (O \ P) (O.erase x)
    have hi : (O \ P) ∩ (O.erase x) = O \ insert x P := by
      ext y
      by_cases he : y = x
      · simp [he]
      · by_cases hy : y ∈ O <;> simp [he,hy]
    have hu : (O \ P) ∪ (O.erase x) = O := by
      ext y
      by_cases he : y = x
      · simp [he,hxo,hx]
      · by_cases hy : y ∈ O <;> simp [he,hy]
    rw [hi, hu] at hs
    rw [card_insert_of_notMem hx]
    omega

/-- Per-mask projection estimate in additive form. Here D = U ∖ F, S
is the part of the dependency support in F, and J = O ∖ F. -/
theorem projection_add {k : Finset E → ℕ} (hm : Monotone k) (h : RankSubmod k)
    {U O : Finset E} (hO : O ⊆ U) (F : Finset E) :
    let S := (O.filter fun x => k (O.erase x) = k O) ∩ F
    let D := U \ F
    (O ∩ F).card + k (O \ F) + k (D ∪ S) ≤ S.card + k O + k D := by
  let S := (O.filter fun x => k (O.erase x) = k O) ∩ F
  let D := U \ F
  let J := O \ F
  let W := O ∩ F
  let P := W \ S
  have hSW : S ⊆ W := inter_subset_inter (filter_subset _ _) (Subset.refl _)
  have hPO : P ⊆ O := sdiff_subset.trans inter_subset_left
  have hp : ∀ x ∈ P, k (O.erase x) < k O := by
    intro x hx
    obtain ⟨hw,hs⟩ := mem_sdiff.mp hx
    obtain ⟨ho,hf⟩ := mem_inter.mp hw
    exact lt_of_le_of_ne (hm (erase_subset _ _))
      (fun he => hs (mem_inter.mpr ⟨mem_filter.mpr ⟨ho,he⟩,hf⟩))
  have hd := coloop_drop h O P hPO hp
  have he : O \ P = J ∪ S := by
    ext x
    by_cases hs : x ∈ S
    · have hxo := (mem_inter.mp (hSW hs)).1
      simp [P,hs,hxo]
    · by_cases ho : x ∈ O <;> simp [P,W,J,hs,ho]
  rw [he] at hd
  have hjd : J ⊆ D := fun x hx =>
    mem_sdiff.mpr ⟨hO (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hi : J ⊆ D ∩ (J ∪ S) := subset_inter hjd subset_union_left
  have hu : D ∪ (J ∪ S) = D ∪ S := by
    rw [← union_assoc, union_eq_left.mpr hjd]
  have hs := h D (J ∪ S)
  rw [hu] at hs
  have hm' := hm hi
  have hc : P.card + S.card = W.card := card_sdiff_add_card_eq_card hSW
  change W.card + k J + k (D ∪ S) ≤ S.card + k O + k D
  omega

/-- Full deterministic statement, in the actual orientation selected by the
plan. This covers both puncturing and shortening without new hypotheses. -/
theorem Plan.projection_mask (a : Plan m r) (i : ℕ) {O : Finset (Point m)}
    (hO : O ⊆ a.live i) :
    ((O ∩ a.fiber i).card : ℝ) -
        ((a.orientedRank i O : ℝ) - a.orientedRank i (O \ a.fiber i)) ≤
      ((a.dependencies i O ∩ a.fiber i).card : ℝ) -
        a.fiberRank i (a.dependencies i O) := by
  let D := a.live i \ a.fiber i
  let S := a.dependencies i O ∩ a.fiber i
  have hd := projection_add (a.oriented_mono i) (a.oriented_submod i) hO (a.fiber i)
  have he : ((O ∩ a.fiber i).card : ℝ) + a.orientedRank i (O \ a.fiber i) +
      a.orientedRank i (D ∪ S) ≤ (S.card : ℝ) + a.orientedRank i O + a.orientedRank i D := by
    exact_mod_cast hd
  have hm := a.oriented_mono i (show D ⊆ D ∪ S from subset_union_left)
  change _ ≤ (S.card : ℝ) - ((a.orientedRank i (D ∪ S) - a.orientedRank i D : ℕ) : ℝ)
  rw [Nat.cast_sub hm]
  linarith only [he]

/-- Unnormalized redundancy lost by removing the selected fiber from a
fixed mask. Zero extension identifies the remaining observations with the
subset outside the fiber. -/
def Plan.puncturedLoss (a : Plan m r) (i : ℕ) (O : Finset (Point m)) : ℝ :=
  ((O.card : ℝ) - a.orientedRank i O) -
    (((O \ a.fiber i).card : ℝ) - a.orientedRank i (O \ a.fiber i))

def Plan.meanLoss (a : Plan m r) (i : ℕ) (p : ℝ) : ℝ :=
  iid p (fun O : Finset (a.live i) =>
    a.puncturedLoss i (O.map (Function.Embedding.subtype (· ∈ a.live i)))) / N (freeBits m r)

def Plan.depFraction (a : Plan m r) (i : ℕ) (p : ℝ) : ℝ :=
  iid p (fun O : Finset (a.live i) =>
    ((a.dependencies i (O.map (Function.Embedding.subtype (· ∈ a.live i))) ∩
      a.fiber i).card : ℝ)) / N (freeBits m r)

/-- Averaging over the true mask law on the current live coordinates.
There is no product-law assumption on the subset of dependent columns. -/
theorem Plan.projection_avg (a : Plan m r) (i : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    a.meanLoss i p ≤ a.depFraction i p - a.localRank i p := by
  unfold Plan.meanLoss Plan.depFraction Plan.localRank
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ (N_pos_cast _).le
  unfold iid
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro O _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp.1 hp.2 O)
  let A := O.map (Function.Embedding.subtype (· ∈ a.live i))
  have hA : A ⊆ a.live i := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  have hh : ((A \ a.fiber i).card : ℝ) + (A ∩ a.fiber i).card = A.card := by
    exact_mod_cast card_sdiff_add_card_inter A (a.fiber i)
  change a.puncturedLoss i A ≤ ((a.dependencies i A ∩ a.fiber i).card : ℝ) -
    a.fiberRank i (a.dependencies i A)
  unfold Plan.puncturedLoss
  linarith only [hh,a.projection_mask i hA]

/-- Two identities suffice for the normalized projection term.
The first compares two orientations of the successive profiles. The second
is the column probability identity from translation symmetry in the fiber. -/
theorem Plan.projection_of_identities (a : Plan m r) (i : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hloss : ((a.state (i+1)).fibers+1) * (a.now i).red p -
      (a.state (i+1)).fibers * (a.after i).red p = a.meanLoss i p)
    (hdep : a.depFraction i p = p * a.column i p) :
    ((a.state (i+1)).fibers+1) * (a.now i).red p -
      (a.state (i+1)).fibers * (a.after i).red p ≤
      p * a.column i p - a.localRank i p := by
  rw [hloss, ← hdep]
  exact a.projection_avg i hp

end
end RM.History

