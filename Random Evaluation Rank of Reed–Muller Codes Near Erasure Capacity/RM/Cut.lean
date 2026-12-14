import RM.CutCentral

/-!
A uniform rank cut on the actual shortened and punctured code. The
largest maximizer of the rank deficit is a union of surviving fibers.
Its smaller side is controlled by one of the two orientations.
-/
namespace RM.History
open Finset Cut FiberProduct Dependency
open scoped symmDiff
noncomputable section

variable {m r : ℕ}

def saturated (r : ℕ) (S : Finset (Point m)) : Prop :=
  ∀ x ∈ S, ∀ y, label r x = label r y → y ∈ S

theorem saturated.to_cylinder {S : Finset (Point m)} (hs : saturated r S)
    (hb : labelBits m r ≤ m) :
    S = cylinder hb (S.image (front hb)) := by
  ext x
  rw [mem_cylinder]
  constructor
  · exact mem_image_of_mem _
  · intro hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    apply hs y hy
    rw [label_front hb,label_front hb,he]

theorem Plan.saturated_live (a : Plan m r) (i : ℕ) : saturated r (a.live i) := by
  intro x hx y he
  exact mem_filter.mpr ⟨mem_univ _,fun j hj => he ▸ (mem_filter.mp hx).2 j hj⟩

theorem saturated.diff {S T : Finset (Point m)} (hs : saturated r S) (ht : saturated r T) :
    saturated r (S \ T) := by
  intro x hx y he
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hs x h₁ y he,fun hy => h₂ (ht y hy x he.symm)⟩

theorem Plan.worst_cut (a : Plan m r) (i : ℕ) (R : ℝ) :
    ∃ S ⊆ a.live i, saturated r S ∧ ∀ T ⊆ a.live i,
      R * T.card - minorRank r (a.zeros i) T ≤ R * S.card - minorRank r (a.zeros i) S := by
  obtain ⟨S,hs,hm,hl⟩ := largest (minor_submod r (a.zeros i)) (a.live i) R
  refine ⟨S,hs,?_,hm⟩
  intro x hx y he
  let z := x ∆ y
  have hc : (translate z S).card = S.card := card_image_of_injective _ (Dependency.injective z)
  have hz : translate z (a.zeros i) = a.zeros i := Dependency.zeros a i he
  have hu : translate z (a.live i) = a.live i := Dependency.live a i he
  have hsub : translate z S ⊆ a.live i := (image_mono _ hs).trans hu.le
  have hr := Dependency.minor r z (a.zeros i) S
  rw [hz] at hr
  refine hl _ hsub ?_ (mem_image.mpr ⟨x,hx,symmDiff_symmDiff_cancel_left _ _⟩)
  rw [hc,hr]

namespace Plan.CutInput
variable {a : Plan m r} {i j : ℕ} {u₀ : ℝ}

theorem short_bound (h : a.CutInput i j u₀) (hi : i ≤ a.h) (hr : r < m) (d : Bool)
    {S : Finset (Point m)} (hs : S ⊆ a.live i) (hsat : saturated r S)
    (hc : 2*S.card ≤ N m) :
    (a.shortDim i d S:ℝ) ≤ a.cutRate i d * S.card := by
  have he := hsat.to_cylinder a.bits
  have hh := h.small_cut hi hr d (S.image (front a.bits))
    (he ▸ hs) (by rwa [← he])
  rwa [← he] at hh

theorem saturated_rank (h : a.CutInput i j u₀) (hi : i ≤ a.h) (hr : r < m)
    {S : Finset (Point m)} (hs : S ⊆ a.live i) (hsat : saturated r S) :
    (a.state i).rate * S.card ≤ minorRank r (a.zeros i) S := by
  by_cases hc : 2*S.card ≤ N m
  · have hh := h.short_bound hi hr true hs hsat hc
    rw [a.short_dual i hi hr hs,Nat.cast_sub (minor_le_card _ _ _),Plan.cutRate,if_pos rfl] at hh
    linarith only [hh]
  · have hsize := card_le_univ (a.live i)
    rw [card_point] at hsize
    have hc' : 2*(a.live i \ S).card ≤ N m := by
      have hh := card_sdiff_add_card_eq_card hs
      omega
    have hh := h.short_bound hi hr false sdiff_subset ((a.saturated_live i).diff hsat) hc'
    rw [a.short_primal i hi sdiff_subset,Finset.sdiff_sdiff_eq_self hs,
      Nat.cast_sub (minor_changes r _ hs).1,← a.dimension i hi, Plan.cutRate,
      if_neg Bool.false_ne_true,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)] at hh
    linarith only [hh]

/-- Every subset of the surviving coordinates has puncture rank at least
the rate of the current code times the subset size. -/
theorem rank (h : a.CutInput i j u₀) (hi : i ≤ a.h) (hr : r < m)
    (T : Finset (Point m)) (hT : T ⊆ a.live i) :
    (a.state i).rate * T.card ≤ (minorRank r (a.zeros i) T : ℝ) := by
  obtain ⟨S,hs,hsat,hm⟩ := a.worst_cut i (a.state i).rate
  exact sub_nonpos.mp ((hm T hT).trans (sub_nonpos.mpr (h.saturated_rank hi hr hs hsat)))

theorem shortening (h : a.CutInput i j u₀) (hi : i ≤ a.h) (hr : r < m)
    (d : Bool) (T : Finset (Point m)) (hT : T ⊆ a.live i) :
    (a.shortDim i d T : ℝ) ≤ a.cutRate i d * T.card := by
  cases d
  · rw [a.short_primal i hi hT,Nat.cast_sub (minor_changes r _ sdiff_subset).1,
      ← a.dimension i hi,Plan.cutRate,if_neg Bool.false_ne_true]
    have hh := h.rank hi hr (a.live i \ T) sdiff_subset
    rw [card_sdiff_of_subset hT,Nat.cast_sub (card_le_card hT)] at hh
    linarith only [hh]
  · rw [a.short_dual i hi hr hT,Nat.cast_sub (minor_le_card _ _ _),Plan.cutRate,if_pos rfl]
    linarith only [h.rank hi hr T hT]

theorem oriented (h : a.CutInput i j u₀) (hi : i ≤ a.h) (hr : r < m)
    (T : Finset (Point m)) (hT : T ⊆ a.live i) :
    (a.now i).rate * T.card ≤ (a.orientedRank i T : ℝ) := by
  unfold Plan.now Plan.orientedRank
  cases a.rev i
  · exact h.rank hi hr T hT
  · have hh := h.shortening hi hr false T hT
    have hx := (minor_changes r (a.zeros i) (show a.live i \ T ⊆ a.live i from sdiff_subset)).2
    have hc := card_sdiff_add_card_eq_card hT
    have hb : minorRank r (a.zeros i) (a.live i) ≤
        T.card + minorRank r (a.zeros i) (a.live i \ T) := by omega
    rw [a.short_primal i hi hT,Nat.cast_sub (minor_changes r _ sdiff_subset).1,
      Plan.cutRate,if_neg Bool.false_ne_true] at hh
    change (1-(a.state i).rate) * T.card ≤
      ((T.card + minorRank r (a.zeros i) (a.live i \ T) -
        minorRank r (a.zeros i) (a.live i) : ℕ) : ℝ)
    rw [Nat.cast_sub hb,Nat.cast_add]
    linarith only [hh]

end Plan.CutInput

namespace Plan.Secure
variable {a : Plan m r} {i : ℕ}

theorem rank (h : a.Secure i) (hi : i ≤ a.h) (hm : 10^24 ≤ m) (hr : r < m)
    (hc : centralCut m ≤ balance m r) (T : Finset (Point m)) (hT : T ⊆ a.live i) :
    (a.state i).rate * T.card ≤ (minorRank r (a.zeros i) T : ℝ) :=
  (h.cut_input hi hm hr hc).rank hi hr T hT

theorem shortening (h : a.Secure i) (hi : i ≤ a.h) (hm : 10^24 ≤ m) (hr : r < m)
    (hc : centralCut m ≤ balance m r) (d : Bool) (T : Finset (Point m)) (hT : T ⊆ a.live i) :
    (a.shortDim i d T : ℝ) ≤ a.cutRate i d * T.card :=
  (h.cut_input hi hm hr hc).shortening hi hr d T hT

theorem oriented (h : a.Secure i) (hi : i ≤ a.h) (hm : 10^24 ≤ m) (hr : r < m)
    (hc : centralCut m ≤ balance m r) (T : Finset (Point m)) (hT : T ⊆ a.live i) :
    (a.now i).rate * T.card ≤ (a.orientedRank i T : ℝ) :=
  (h.cut_input hi hm hr hc).oriented hi hr T hT

end Plan.Secure

/-- Existence in the central band with the deterministic cut at every
prefix, including the terminal state. -/
theorem secure_rank_sequence (hm : 10^24 ≤ m) (hr : r < m) (hc : centralCut m ≤ balance m r) :
    ∃ a : Plan m r, a.Secure a.h ∧ (∀ j < a.h, ∃ p, a.Candidate j p) ∧
      ∀ i ≤ a.h, ∀ T ⊆ a.live i,
        (a.state i).rate * T.card ≤ (minorRank r (a.zeros i) T : ℝ) := by
  obtain ⟨a,hs,hsel⟩ := Plan.secure_sequence hm hr (Contact.scale_of_central hc)
    (central_guard hm hc)
  exact ⟨a,hs,hsel,fun i hi T ht => (hs.prev hi).rank hi hm hr hc T ht⟩

end
end RM.History
