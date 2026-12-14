import RM.Geometry
import RM.Projection
import RM.Mask

/-!
The normalized mean redundancy lost in one step is computed in the
orientation before that step, on both sides. We prove this identification
for the actual shortened and punctured observation ranks. The formulas
are polynomial identities and do not require a bound on the mask bias.
-/
namespace RM.History
open Finset
noncomputable section

variable {m r : ℕ}

private theorem split_minor (r : ℕ) (D U F : Finset (Point m)) (h : F ⊆ U) :
    minorRank r D U = minorRank r D F + minorRank r (D ∪ F) (U \ F) := by
  have he : D ∪ F ∪ (U \ F) = D ∪ U := by
    rw [union_assoc, union_sdiff_of_subset h]
  have h₁ := rank_mono r (show D ⊆ D ∪ F from subset_union_left)
  have h₂ := rank_mono r (show D ∪ F ⊆ D ∪ U from union_subset_union_right h)
  unfold minorRank
  rw [he]
  omega

/-- Apply the selected orientation to either state of the transition. -/
private def rankIn (a : Plan m r) (i : ℕ) (rev : Bool) (O : Finset (Point m)) :=
  if rev then O.card + minorRank r (a.zeros i) (a.live i \ O) -
      minorRank r (a.zeros i) (a.live i)
  else minorRank r (a.zeros i) O

private theorem next_zeros (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    a.zeros (i+1) = if a.rev i then a.zeros i ∪ a.fiber i else a.zeros i := by
  ext x
  have he : x ∈ a.zeros (i+1) ↔ x ∈ a.zeros i ∨
      a.rev i = true ∧ label r x = a.target i := by
    simp only [Plan.zeros, mem_filter, mem_univ, true_and, range_add_one, exists_mem_insert]
    exact or_comm
  rw [he]
  cases a.rev i <;> simp [a.mem_fiber_iff i hi]

private theorem next_rank (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (hl : a.live (i+1) = a.live i \ a.fiber i)
    {O : Finset (Point m)} (ho : O ⊆ a.live (i+1)) :
    rankIn a (i+1) (a.rev i) O = a.orientedRank i O := by
  have hf : a.fiber i ⊆ a.live i := filter_subset _ _
  have hs : a.fiber i ⊆ a.live i \ O := by
    rw [hl] at ho
    exact fun x hx => mem_sdiff.mpr ⟨hf hx, fun h => (mem_sdiff.mp (ho h)).2 hx⟩
  have he : (a.live i \ a.fiber i) \ O = (a.live i \ O) \ a.fiber i := by
    ext x
    simp only [mem_sdiff, and_left_comm, and_comm]
  unfold rankIn Plan.orientedRank
  rw [next_zeros a i hi, hl, he]
  cases a.rev i
  · rfl
  · simp only [if_true]
    rw [split_minor _ _ _ _ hf, split_minor _ _ _ _ hs]
    omega

private theorem zero_minor (r : ℕ) (O : Finset (Point m)) :
    minorRank r ∅ O = obsRank r O := by
  have he := rank_le_size r (∅ : Finset (Point m))
  rw [card_empty, Nat.le_zero] at he
  simp [minorRank, he]

private theorem initial_sets (a : Plan m r) :
    a.zeros 0 = ∅ ∧ a.live 0 = univ := by
  simp [Plan.zeros, Plan.live]

private theorem rate_card (a : Plan m r) (i : ℕ) (hu : 0 < (a.live i).card) :
    ((a.live i).card : ℝ) * (a.state i).rate = minorRank r (a.zeros i) (a.live i) := by
  unfold Plan.state Plan.base
  split
  next hi =>
    subst i
    have hr := rank_nullity r (univ : Finset (Point m))
    rw [full, add_zero] at hr
    rw [(initial_sets a).1, (initial_sets a).2, zero_minor, hr, card_univ, card_point]
    exact N_mul_rate _ _
  next =>
    change _ * (_ / _) = _
    exact mul_div_cancel₀ _ (show ((a.live i).card : ℝ) ≠ 0 by positivity)

private theorem avg_diff {E : Type} (S : Finset E) (p : ℝ) (f g : Finset E → ℝ) :
    Support.avg S p (fun O => f O - g O) = Support.avg S p f - Support.avg S p g := by
  simp only [Support.avg, mul_sub, sum_sub_distrib]

private theorem red_card (a : Plan m r) (i : ℕ) (hu : 0 < (a.live i).card) (p : ℝ) :
    ((a.live i).card : ℝ) * (a.state i).red p =
      Support.avg (a.live i) p (fun O => (O.card:ℝ) - minorRank r (a.zeros i) O) := by
  unfold Plan.state Plan.base
  split
  next hi =>
    subst i
    rw [(initial_sets a).1, (initial_sets a).2, card_univ, card_point]
    simp only [initial, mul_div_cancel₀ _ (N_pos_cast _).ne', zero_minor,
      Support.avg, powerset_univ, card_univ, iid, mass, redundancy]
  next =>
    rw [← Mask.expect_map]
    simp only [minorProfile, card_map,
      mul_div_cancel₀ _ (show ((a.live i).card : ℝ) ≠ 0 by positivity)]

private theorem oriented_card (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) (p : ℝ) (rev : Bool) :
    ((a.live i).card : ℝ) * ((a.state i).orient rev).red p =
      Support.avg (a.live i) p (fun O => (O.card:ℝ) - rankIn a i rev O) := by
  have hu : 0 < (a.live i).card := by
    have hm : 0 < M m r := by unfold M; positivity
    have hh : (i : ℝ) ≤ a.h := by exact_mod_cast hi
    have hh' : 0 < M m r - i := by linarith only [hm,hh,a.h_bound]
    suffices h : (0 : ℝ) < (a.live i).card by exact_mod_cast h
    rw [a.card_live i hi, a.count]
    exact mul_pos hh' (N_pos_cast _)
  cases rev
  · exact red_card a i hu p
  let U := a.live i
  let k := minorRank r (a.zeros i)
  have he : Support.avg U p (fun O => (O.card:ℝ) - rankIn a i true O) =
      Support.avg U p (fun O => (k U:ℝ) - k (U \ O)) := by
    apply Mask.agree
    intro O ho
    have hb : k U ≤ O.card + k (U \ O) := by
      have hd := (minor_changes r (a.zeros i) (show U \ O ⊆ U from sdiff_subset)).2
      have hc := card_sdiff_of_subset ho
      have hs := card_le_card ho
      change minorRank r (a.zeros i) U ≤ O.card + minorRank r (a.zeros i) (U \ O)
      omega
    change (O.card : ℝ) - ((O.card + k (U \ O) - k U : ℕ) : ℝ) = _
    rw [Nat.cast_sub hb, Nat.cast_add]
    ring
  change (U.card : ℝ) * ((a.state i).red (1-p) + p - (1 - (a.state i).rate)) = _
  rw [he, avg_diff, Mask.total, Mask.complement U p (fun O => (k O : ℝ))]
  have hx := red_card a i hu (1-p)
  rw [avg_diff, Mask.card] at hx
  dsimp only [U,k]
  linarith only [hx, rate_card a i hu]

/-- Expected loss under actual Bernoulli observations. The same orientation
is used on both states, even if the next deletion will switch orientations. -/
theorem Plan.loss_identity (a : Plan m r) (i : ℕ) (hi : i < a.h) (p : ℝ) :
    ((a.state (i+1)).fibers+1) * (a.now i).red p -
      (a.state (i+1)).fibers * (a.after i).red p = a.meanLoss i p := by
  let f := fun O : Finset (Point m) => (O.card:ℝ) - a.orientedRank i O
  have hsub : a.live (i+1) ⊆ a.live i := by rw [a.next_live]; exact sdiff_subset
  have hnext : Support.avg (a.live (i+1)) p
      (fun O => (O.card:ℝ) - rankIn a (i+1) (a.rev i) O) =
        Support.avg (a.live i) p (fun O => f (O \ a.fiber i)) := by
    calc
      _ = Support.avg (a.live (i+1)) p f := by
        apply Mask.agree
        intro O ho
        rw [next_rank a i hi (a.next_live i) ho]
      _ = _ := by
        rw [← Mask.keep _ _ hsub p f]
        apply Mask.agree
        intro O ho
        have he : O ∩ a.live (i+1) = O \ a.fiber i := by
          rw [a.next_live]
          ext x
          simp only [mem_inter, mem_sdiff]
          exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,ho h.1,h.2⟩⟩
        rw [he]
  have hc : (a.state (i+1)).fibers+1 = (a.state i).fibers := by
    rw [a.count, a.count, Nat.cast_add, Nat.cast_one]
    ring
  rw [hc, Plan.meanLoss, Mask.expect_map, eq_div_iff (N_pos_cast _).ne']
  unfold Plan.now Plan.after
  rw [sub_mul, mul_right_comm (a.state i).fibers, mul_right_comm (a.state (i+1)).fibers,
    ← a.card_live i hi.le, ← a.card_live (i+1) hi,
    oriented_card a i hi.le, oriented_card a (i+1) hi, hnext]
  exact (avg_diff (a.live i) p f (fun O => f (O \ a.fiber i))).symm

end
end RM.History
