import RM.FiberAverage

/-!
The selected fiber has supported code RM(r₀−t,d), where t is the first
degree admitting the required label vector. This identity holds for
all deletion histories. The supported rank and the rate loss refer to
the same matrix and the same orientation.
-/
namespace RM.History
open Finset FiberProduct
noncomputable section

variable {m r : ℕ}

theorem Plan.live_card_pos (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) : 0 < (a.live i).card := by
  have hm : 0 < M m r := by unfold M; positivity
  have hh : (i : ℝ) ≤ a.h := by exact_mod_cast hi
  have hh' : 0 < M m r - i := by linarith only [hm,hh,a.h_bound]
  suffices h : (0 : ℝ) < (a.live i).card by exact_mod_cast h
  rw [a.card_live i hi, a.count]
  exact mul_pos hh' (N_pos_cast _)

theorem Plan.dimension (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) :
    ((a.live i).card : ℝ) * (a.state i).rate =
      minorRank r (a.zeros i) (a.live i) := by
  have h := a.live_card_pos i hi
  unfold Plan.state Plan.base
  split
  next hz =>
    subst i
    have hr := rank_nullity r (univ : Finset (Point m))
    rw [full,add_zero] at hr
    have he := rank_le_size r (∅ : Finset (Point m))
    rw [card_empty,Nat.le_zero] at he
    have hu : a.live 0 = univ := by simp [Plan.live]
    have hx : a.zeros 0 = ∅ := by simp [Plan.zeros]
    change ((a.live 0).card : ℝ) * rate m r = minorRank r (a.zeros 0) (a.live 0)
    rw [hu,hx,minorRank,empty_union,he,Nat.sub_zero,hr,card_univ,card_point]
    exact N_mul_rate _ _
  next =>
    change _ * (_ / _) = _
    exact mul_div_cancel₀ _ (show ((a.live i).card : ℝ) ≠ 0 by positivity)

theorem Plan.zeros_update (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    a.zeros (i+1) = if a.rev i then a.zeros i ∪ a.fiber i else a.zeros i := by
  ext x
  have he : x ∈ a.zeros (i+1) ↔ x ∈ a.zeros i ∨
      a.rev i = true ∧ label r x = a.target i := by
    simp only [Plan.zeros,mem_filter,mem_univ,true_and,range_add_one,exists_mem_insert]
    exact or_comm
  rw [he]
  cases a.rev i <;> simp [a.mem_fiber_iff i hi]

/-- Orient the dimension of a shortened code. -/
theorem Plan.dimension_oriented (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) (rev : Bool) :
    ((a.live i).card : ℝ) * ((a.state i).orient rev).rate =
      ((if rev then (a.live i).card - minorRank r (a.zeros i) (a.live i)
          else minorRank r (a.zeros i) (a.live i) : ℕ) : ℝ) := by
  cases rev
  · exact a.dimension i hi
  · change ((a.live i).card : ℝ) * (1-(a.state i).rate) =
      (((a.live i).card - minorRank r (a.zeros i) (a.live i) : ℕ) : ℝ)
    rw [mul_sub,mul_one,a.dimension i hi,Nat.cast_sub (minor_le_card _ _ _)]

theorem Plan.current_dimension (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    ((a.live i).card : ℝ) * (a.now i).rate = (a.orientedRank i (a.live i) : ℝ) := by
  have hz : minorRank r (a.zeros i) ∅ = 0 := by simp [minorRank]
  rw [Plan.now,a.dimension_oriented i hi.le]
  have hu : a.live i \ a.live i = ∅ := by simp
  simp only [Plan.orientedRank,hu,hz,Nat.add_zero]

theorem Plan.after_dimension (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    ((a.live (i+1)).card : ℝ) * (a.after i).rate =
      (a.orientedRank i (a.live (i+1)) : ℝ) := by
  rw [Plan.after,a.dimension_oriented (i+1) hi,a.next_live,a.zeros_update i hi]
  unfold Plan.orientedRank
  cases a.rev i
  · rfl
  · have hf : a.fiber i ⊆ a.live i := filter_subset _ _
    simp only [if_true,Finset.sdiff_sdiff_eq_self hf]
    have he : a.zeros i ∪ a.fiber i ∪ (a.live i \ a.fiber i) =
        a.zeros i ∪ a.live i := by rw [union_assoc,union_sdiff_of_subset hf]
    have h₁ := rank_mono r (show a.zeros i ⊆ a.zeros i ∪ a.fiber i from subset_union_left)
    have h₂ := rank_mono r (show a.zeros i ∪ a.fiber i ⊆ a.zeros i ∪ a.live i
      from union_subset_union_right hf)
    congr 1
    unfold minorRank
    rw [he]
    omega

/-- A rate loss measured in units of one fiber is the normalized dimension
of the code supported on that fiber. -/
theorem Plan.loss_rank (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    a.loss i = (a.fiberRank i univ : ℝ) / N (freeBits m r) := by
  have hf : a.fiber i ⊆ a.live i := filter_subset _ _
  have hs : a.live (i+1) ⊆ a.live i := by rw [a.next_live]; exact sdiff_subset
  have he : a.fiberRank i univ =
      a.orientedRank i (a.live i) - a.orientedRank i (a.live (i+1)) := by
    simp only [Plan.fiberRank,univ_inter,sdiff_union_of_subset hf,a.next_live]
  have h₁ := a.current_dimension i hi
  have h₂ := a.after_dimension i hi
  rw [a.card_live i hi.le] at h₁
  rw [a.card_live (i+1) hi] at h₂
  rw [eq_div_iff (N_pos_cast _).ne',he,Nat.cast_sub (a.oriented_mono i hs),← h₁,← h₂]
  have hl : a.loss i = (a.state i).fibers * (a.now i).rate -
      (a.state (i+1)).fibers * (a.after i).rate := by
    unfold Plan.loss Plan.now Plan.after
    cases a.rev i <;> rfl
  rw [hl]
  ring

theorem Plan.supported (a : Plan m r) (i : ℕ) (hi : i < a.h) (hr : r < m)
    {t : ℕ} (ht : a.firstOrder i t) :
    a.loss i = Overlap.rate (freeBits m r) (a.order i t) := by
  rw [a.loss_rank i hi,a.fiberRank_eq i hi hr ht,a.freeMask_univ i hi]
  exact full_rate _ _

end
end RM.History
