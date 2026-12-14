import RM.LocalBridge
import RM.IsoTail
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace RM.History
open Finset Real Support Signed
noncomputable section

namespace Contact
variable {E : Type} [DecidableEq E]

/-- Difference between masks that differ at one coordinate. -/
def influence (f : Finset E → ℝ) (j : E) (O : Finset E) :=
  f (insert j (O.erase j)) - f (O.erase j)

theorem russo (S : Finset E) (p : ℝ) (f : Finset E → ℝ) :
    HasDerivAt (fun q => avg S q f)
      (∑ j ∈ S, avg S p (influence f j)) p := by
  induction S using Finset.induction_on generalizing f with
  | empty => simpa using hasDerivAt_const p (f ∅)
  | @insert j S hj ih =>
    let g := fun O => f (insert j O)
    have h := ((((hasDerivAt_id p).const_sub 1).mul (ih f)).add
      ((hasDerivAt_id p).mul (ih g)))
    have hd : avg (insert j S) p (influence f j) = avg S p g - avg S p f := by
      have h₀ : avg S p (influence f j) = avg S p g - avg S p f := by
        have he : avg S p (influence f j) = avg S p (fun O => g O - f O) := by
          apply Mask.agree
          intro O ho
          simp only [influence, erase_eq_of_notMem (notMem_mono ho hj), g]
        rw [he]
        simp only [avg, mul_sub, sum_sub_distrib]
      have h₁ (O : Finset E) : influence f j (insert j O) = influence f j O := by
        simp [influence]
      rw [avg_insert hj]
      simp only [h₁,h₀]
      ring
    have hc (x : E) (hx : x ∈ S) :
        avg (insert j S) p (influence f x) =
        (1-p)*avg S p (influence f x) + p*avg S p (influence g x) := by
      have hne : j ≠ x := fun he => hj (he ▸ hx)
      have he (O : Finset E) : influence f x (insert j O) = influence g x O := by
        simp only [influence, erase_insert_of_ne hne, g, insert_comm x j]
      rw [avg_insert hj]
      simp only [he]
    rw [show (fun q => avg (insert j S) q f) =
      (fun q => (1-q)*avg S q f + q*avg S q g) from funext fun _ => avg_insert hj _ f,
      sum_insert hj, hd, sum_congr rfl hc, sum_add_distrib, ← mul_sum, ← mul_sum]
    convert h using 1
    all_goals first | rfl | (simp only [id_eq]; ring)

theorem ends (S : Finset E) (f : Finset E → ℝ) :
    avg S 0 f = f ∅ ∧ avg S 1 f = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j S hj ih =>
    simp [avg_insert hj, (ih f).1, (ih (fun O => f (insert j O))).2]

theorem expectation_mono (S : Finset E) {f : Finset E → ℝ} (hf : Monotone f) :
    MonotoneOn (fun p => avg S p f) (Set.Icc (0:ℝ) 1) := by
  intro p hp q hq h
  have hn := avg_anti S hp.1 h hq.2
    (f:=fun O => -f O) (fun _ _ h' => neg_le_neg (hf h'))
  simpa only [avg, mul_neg, sum_neg_distrib, neg_le_neg_iff] using hn

end Contact


variable {m r : ℕ}

theorem Plan.live_pos (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) :
    0 < ((a.live i).card : ℝ) := by
  have hm : 0 < M m r := by unfold M; positivity
  have hh : (i : ℝ) ≤ a.h := by exact_mod_cast hi
  have hh' : 0 < M m r - i := by linarith only [hm,hh,a.h_bound]
  rw [a.card_live i hi, a.count]
  exact mul_pos hh' (N_pos_cast _)

namespace Contact

private theorem zero_minor (r : ℕ) (O : Finset (Point m)) :
    minorRank r ∅ O = obsRank r O := by
  have he := rank_le_size r (∅ : Finset (Point m))
  rw [card_empty, Nat.le_zero] at he
  simp [minorRank, he]

private theorem initial_sets (a : Plan m r) :
    a.zeros 0 = ∅ ∧ a.live 0 = univ := by
  simp [Plan.zeros, Plan.live]

theorem rate_card (a : Plan m r) (i : ℕ) (hu : 0 < (a.live i).card) :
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

theorem red_card (a : Plan m r) (i : ℕ) (hu : 0 < (a.live i).card) (p : ℝ) :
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


end Contact

open Contact

/-- Count redundancy on the chosen side of a genuine mixed minor. -/
theorem Plan.now_card (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) (p : ℝ) :
    ((a.live i).card : ℝ) * (a.now i).red p =
      avg (a.live i) p (fun O => (O.card:ℝ) - a.orientedRank i O) := by
  have hu : 0 < (a.live i).card := by exact_mod_cast a.live_pos i hi
  unfold Plan.now Plan.orientedRank
  cases a.rev i
  · exact red_card a i hu p
  let U := a.live i
  let k := minorRank r (a.zeros i)
  have he : Support.avg U p (fun O => (O.card:ℝ) - ((O.card + k (U \ O) - k U : ℕ) : ℝ)) =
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
  simp only [if_true]
  rw [he, avg_diff, Mask.total, Mask.complement U p (fun O => (k O : ℝ))]
  have hx := red_card a i hu (1-p)
  rw [avg_diff, Mask.card] at hx
  dsimp only [U,k]
  linarith only [hx, rate_card a i hu]




theorem Plan.now_zero (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) : (a.now i).red 0 = 0 := by
  apply mul_left_cancel₀ (a.live_pos i hi).ne'
  rw [mul_zero, a.now_card i hi, (ends _ _).1]
  simp [Plan.orientedRank, minorRank]

theorem Plan.now_one (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) :
    (a.now i).red 1 = 1 - (a.now i).rate := by
  have hu : 0 < (a.live i).card := by exact_mod_cast a.live_pos i hi
  apply mul_left_cancel₀ (a.live_pos i hi).ne'
  rw [a.now_card i hi, (ends _ _).2]
  unfold Plan.now Plan.orientedRank
  cases a.rev i
  · change _ = _ * (1-(a.state i).rate)
    rw [mul_sub, mul_one, rate_card a i hu]
    rfl
  · change _ = _ * (1-(1-(a.state i).rate))
    rw [sub_sub_cancel, rate_card a i hu]
    have he : minorRank r (a.zeros i) (a.live i \ a.live i) = 0 := by simp [minorRank]
    simp only [if_true, he, add_zero, Nat.cast_sub (minor_le_card _ _ _), sub_sub_cancel]

theorem Plan.rank_single (a : Plan m r) (i : ℕ) (x : Point m) :
    a.orientedRank i {x} ≤ 1 := by
  unfold Plan.orientedRank
  cases a.rev i
  · exact (minor_le_card _ _ _).trans (card_singleton x).le
  · have hh := (minor_changes r (a.zeros i)
      (show a.live i \ {x} ⊆ a.live i from sdiff_subset)).1
    simp only [if_true, card_singleton]
    omega

/-- Closure indicator of a column, evaluated after deleting this column. -/
def Plan.spanned (a : Plan m r) (i : ℕ) (x : Point m) (O : Finset (Point m)) : ℝ :=
  if a.orientedRank i (insert x (O.erase x)) = a.orientedRank i (O.erase x) then 1 else 0

def Plan.site (a : Plan m r) (i : ℕ) (p : ℝ) (x : Point m) :=
  avg (a.live i) p (a.spanned i x)

theorem Plan.site_target (a : Plan m r) (i : ℕ) (p : ℝ) :
    a.site i p (a.target i) = a.column i p := by
  rw [Plan.site, ← Mask.expect_map]
  rfl

theorem Plan.red_influence (a : Plan m r) (i : ℕ) (x : Point m) :
    influence (fun O => (O.card:ℝ) - a.orientedRank i O) x = a.spanned i x := by
  funext O
  let S := O.erase x
  have hs := a.oriented_submod i S {x}
  rw [union_singleton] at hs
  have hr := a.rank_single i x
  have hl := a.oriented_mono i (subset_insert x S)
  change (((insert x S).card:ℝ) - a.orientedRank i (insert x S)) -
    (S.card - (a.orientedRank i S:ℝ)) =
    if a.orientedRank i (insert x S) = a.orientedRank i S then 1 else 0
  rw [card_insert_of_notMem (show x ∉ S from notMem_erase _ _), Nat.cast_add, Nat.cast_one]
  split
  next he => rw [he]; ring
  next =>
    have he : a.orientedRank i (insert x S) = a.orientedRank i S + 1 := by omega
    rw [he, Nat.cast_add, Nat.cast_one]
    ring

theorem Plan.spanned_mono (a : Plan m r) (i : ℕ) (x : Point m) :
    Monotone (a.spanned i x) := by
  intro O P h
  have hsub : O.erase x ⊆ P.erase x := erase_subset_erase x h
  have hs := a.oriented_submod i (insert x (O.erase x)) (P.erase x)
  have he : insert x (O.erase x) ∩ P.erase x = O.erase x := by
    ext y
    by_cases hxy : y = x
    · simp [hxy]
    · simp only [mem_inter, mem_insert, hxy, false_or, and_iff_left_iff_imp]
      exact fun hy => hsub hy
  rw [he, insert_union, union_eq_right.mpr hsub] at hs
  have hl := a.oriented_mono i (subset_insert x (P.erase x))
  unfold Plan.spanned
  split_ifs <;> first | norm_num1; done | omega

/-- Exact derivative of the oriented redundancy polynomial. -/
theorem Plan.red_deriv (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) (p : ℝ) :
    HasDerivAt (a.now i).red ((∑ x ∈ a.live i, a.site i p x) / (a.live i).card) p := by
  have he : (a.now i).red = fun q => avg (a.live i) q
      (fun O => (O.card:ℝ) - a.orientedRank i O) / (a.live i).card := by
    funext q
    rw [eq_div_iff (a.live_pos i hi).ne', mul_comm, a.now_card i hi]
  rw [he]
  simpa only [a.red_influence, Plan.site] using
    (russo (a.live i) p (fun O => (O.card:ℝ) - a.orientedRank i O)).div_const
      ((a.live i).card:ℝ)

theorem Plan.red_deriv_mono (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) :
    MonotoneOn (deriv (a.now i).red) (Set.Icc (0:ℝ) 1) := by
  intro p hp q hq h
  rw [(a.red_deriv i hi p).deriv, (a.red_deriv i hi q).deriv]
  apply div_le_div_of_nonneg_right _ (a.live_pos i hi).le
  exact sum_le_sum fun x _ => expectation_mono _ (a.spanned_mono i x) hp hq h

theorem Plan.red_twice (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) :
    Differentiable ℝ (deriv (a.now i).red) := by
  rw [show deriv (a.now i).red = fun q => (∑ x ∈ a.live i, a.site i q x) / (a.live i).card
      from funext fun q => (a.red_deriv i hi q).deriv]
  apply Differentiable.div_const
  apply Differentiable.fun_sum
  intro x _
  exact fun q => (russo _ q (a.spanned i x)).differentiableAt

end
end RM.History
