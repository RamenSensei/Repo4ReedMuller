import RM.Support

/-!
For the actual rank curve of a mixed minor the excess over the positive
part reaches its maximum at the rate. Three scalar tests suffice for
the terminal estimate. No assumption on derivatives is required.
-/
namespace RM
open Finset
noncomputable section

namespace Signed

/-- The expected redundancy is nondecreasing. Its difference with the
    observation density is nonincreasing. -/
structure Corner (A : Profile) : Prop where
  rate_mem : A.rate ∈ Set.Icc (0:ℝ) 1
  left : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 → A.red p ≤ A.red q
  right : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 → A.red q - q ≤ A.red p - p

theorem Corner.peak {A : Profile} (h : Corner A) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    A.red p - max (p-A.rate) 0 ≤ A.red A.rate := by
  rcases le_total p A.rate with hl | hr
  · rw [max_eq_right (sub_nonpos.mpr hl),sub_zero]
    exact h.left hp.1 hl h.rate_mem.2
  · rw [max_eq_left (sub_nonneg.mpr hr)]
    linarith only [h.right h.rate_mem.1 hr hp.2]

/-- At each of R-w and R+w only test when the point belongs to [0,1].
    The value at R is always tested. -/
structure ThreePoints (A : Profile) (b : ℝ) : Prop where
  positive : 0 < A.width
  center : A.red A.rate ≤ A.width * soft (-1)
  left : 0 ≤ A.rate - A.width → A.red (A.rate - A.width) ≤ b
  right : A.rate + A.width ≤ 1 → A.red (A.rate + A.width) - A.width ≤ b

theorem ThreePoints.terminal {A : Profile} {b : ℝ} (ht : ThreePoints A b)
    (h : Corner A) : TerminalInput A b := by
  refine ⟨ht.positive,fun p hp => ⟨?_,fun _ => (h.peak hp).trans ht.center⟩⟩
  intro hf
  rcases lt_abs.mp hf with hr | hl
  · have hh : A.rate + A.width ≤ p := by linarith only [hr]
    have h₁ := h.right (add_nonneg h.rate_mem.1 ht.positive.le) hh hp.2
    have h₂ := ht.right (hh.trans hp.2)
    rw [max_eq_left (ht.positive.trans hr).le]
    linarith only [h₁,h₂]
  · have hh : p ≤ A.rate - A.width := by linarith only [hl]
    rw [max_eq_right (by linarith only [hl,ht.positive] : p-A.rate ≤ 0),sub_zero]
    exact (h.left hp.1 hh ((sub_le_self _ ht.positive.le).trans h.rate_mem.2)).trans
      (ht.left (hp.1.trans hh))

end Signed

namespace History

variable {m r : ℕ}

/-- Monotonicity and the single-column bound survive shortening on D.
    The second inequality states monotonicity of the redundant count. -/
theorem minor_changes (r : ℕ) (D : Finset (Point m)) {S T : Finset (Point m)} (h : S ⊆ T) :
    minorRank r D S ≤ minorRank r D T ∧
    minorRank r D T + S.card ≤ minorRank r D S + T.card := by
  have hh : D ∪ S ⊆ D ∪ T := union_subset_union_right h
  have h₁ := rank_nullity r (D ∪ S)
  have h₂ := rank_nullity r (D ∪ T)
  have h₃ := defect_anti r hh
  have h₄ := defect_loss r hh
  have h₅ := card_union_add_card_inter D S
  have h₆ := card_union_add_card_inter D T
  have h₇ := card_le_card (inter_subset_inter (Subset.refl D) h)
  have h₈ := card_le_card h
  unfold minorRank
  omega

theorem minor_le_card (r : ℕ) (D U : Finset (Point m)) : minorRank r D U ≤ U.card := by
  simpa [minorRank] using (minor_changes r D (empty_subset U)).2


private theorem iid_mono {E : Type} [Fintype E] {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1) {f : Finset E → ℝ} (hf : Monotone f) :
    iid p f ≤ iid q f := by
  classical
  have hh : Antitone (fun O => -f O) := fun _ _ h => neg_le_neg (hf h)
  simpa only [Support.avg,powerset_univ,card_univ,iid,mass,mul_neg,sum_neg_distrib,
    neg_le_neg_iff] using Support.avg_anti univ hp hpq hq hh

private theorem rank_curve {E : Type} [Fintype E] (k : Finset E → ℕ)
    (hk : ∀ {S T : Finset E}, S ⊆ T → k S ≤ k T ∧ k T + S.card ≤ k S + T.card)
    (n : ℕ) (hn : Fintype.card E = n) (R w f : ℝ) (hr : R ∈ Set.Icc (0:ℝ) 1) :
    Signed.Corner ⟨R,w,f,fun p => iid p (fun O => (O.card : ℝ) - k O) / n⟩ := by
  have h₁ : Monotone (fun O : Finset E => (k O : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (hk h).1
  have h₂ : Monotone (fun O : Finset E => (O.card : ℝ) - k O) := by
    intro S T h
    have hh : (k T : ℝ) + S.card ≤ (k S : ℝ) + T.card := by exact_mod_cast (hk h).2
    dsimp
    linarith only [hh]
  refine ⟨hr,fun hp hpq hq => div_le_div_of_nonneg_right
    (iid_mono hp hpq hq h₂) (Nat.cast_nonneg _),?_⟩
  intro p q hp hpq hq
  have he (z : ℝ) :
      iid z (fun O => (O.card : ℝ) - k O) =
      (n : ℝ)*z - iid z (fun O => (k O : ℝ)) := by
    have hcard := iid_card E z
    rw [hn] at hcard
    rw [← hcard]
    simp only [iid,mul_sub,sum_sub_distrib]
  change iid q (fun O => (O.card : ℝ) - k O) / n - q ≤
    iid p (fun O => (O.card : ℝ) - k O) / n - p
  rcases Nat.eq_zero_or_pos n with hz | hn'
  · simpa [hz] using hpq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  rw [he,he, sub_div, sub_div, mul_div_cancel_left₀ _ hn0.ne',
    mul_div_cancel_left₀ _ hn0.ne']
  linarith only [div_le_div_of_nonneg_right (iid_mono hp hpq hq h₁) hn0.le]

theorem minor_corner (r : ℕ) (D U : Finset (Point m)) (f w : ℝ) :
    Signed.Corner {minorProfile r D U f with width := w} := by
  let e := Function.Embedding.subtype (· ∈ U)
  let k := fun O : Finset U => minorRank r D (O.map e)
  have hk : ∀ {S T : Finset U}, S ⊆ T → k S ≤ k T ∧ k T + S.card ≤ k S + T.card := by
    intro S T h
    simpa only [card_map,k] using minor_changes r D
      (show S.map e ⊆ T.map e from map_subset_map.mpr h)
  have hr : (minorRank r D U : ℝ) / U.card ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.mpr (minor_le_card r D U)) (Nat.cast_nonneg _)⟩
  exact rank_curve k hk U.card (Fintype.card_coe U) _ w f hr


theorem initial_corner (m r : ℕ) (w : ℝ) :
    Signed.Corner {initial m r with width := w} := by
  have hk : ∀ {S T : Finset (Point m)}, S ⊆ T →
      obsRank r S ≤ obsRank r T ∧ obsRank r T + S.card ≤ obsRank r S + T.card := by
    intro S T h
    have h₁ := rank_nullity r S
    have h₂ := rank_nullity r T
    have h₃ := defect_anti r h
    have h₄ := defect_loss r h
    have h₅ := card_le_card h
    omega
  exact rank_curve (obsRank r) hk (N m) (card_point m) _ w (M m r) (rate_mem m r)

/-- Includes the original code and every state of the actual mixed minor plan. -/
theorem Plan.corner (a : Plan m r) (i : ℕ) : Signed.Corner (a.state i) := by
  change Signed.Corner {a.base i with width := (a.state i).width}
  unfold Plan.base
  split
  · exact initial_corner _ _ _
  · exact minor_corner _ _ _ _ _

theorem Plan.peak (a : Plan m r) (i : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (a.state i).red p - max (p-(a.state i).rate) 0 ≤
      (a.state i).red (a.state i).rate :=
  (a.corner i).peak hp

theorem Plan.terminal_of_three (a : Plan m r)
    (ht : Signed.ThreePoints (a.state a.h) (width m r)) :
    Signed.TerminalInput (a.state a.h) (width m r) :=
  ht.terminal (a.corner a.h)

end History

/-- Sufficient middle-band input with only three evaluations of the
    terminal rank curve. See last_three for the terminal estimate. -/
def ThreePointInput (m r : ℕ) : Prop :=
  ∃ a : History.Plan m r, (∀ i < a.h, a.contact i) ∧
    Signed.ThreePoints (a.state a.h) (width m r)

theorem ThreePointInput.toComparison {m r : ℕ} (h : ThreePointInput m r) :
    ComparisonInput m r := by
  obtain ⟨a,hs,ht⟩ := h
  exact ⟨a,hs,a.terminal_of_three ht⟩

def ThreePointComparison : Prop :=
  ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, scale m ≤ balance m r → ThreePointInput m r

theorem comparison_of_three (h : ThreePointComparison) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, scale m ≤ balance m r → ComparisonInput m r := by
  obtain ⟨m₀,hm₀⟩ := h
  exact ⟨m₀,fun m hm r hr hb => (hm₀ m hm r hr hb).toComparison⟩

end
end RM

