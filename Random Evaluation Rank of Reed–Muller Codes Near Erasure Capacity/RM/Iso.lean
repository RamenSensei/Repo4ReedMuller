import RM.Recovery
import RM.Support
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace RM.Iso
noncomputable section
open Real Pivotal Support Finset

/-- Scalar hypotheses used in tensorization. -/
structure Profile (I : ℝ → ℝ) : Prop where
  zero : I 0 = 0
  one : I 1 = 0
  nonneg : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ I x
  bit : ∀ (p x y : ℝ), 0 < p → p < 1 → 0 ≤ y → y ≤ x → x ≤ 1 →
    I ((1-p)*x + p*y) ≤ (1-p)*√((I x)^2 + (4/(1-p)*(x-y))^2) + p*I y

variable {E : Type}

def len (S : Finset E) (a : ℝ) (x : E → ℝ) : ℝ := √(a^2 + ∑ i ∈ S, (x i)^2)

theorem len_nonneg (S : Finset E) (a : ℝ) (x : E → ℝ) : 0 ≤ len S a x :=
  Real.sqrt_nonneg _

theorem len_sq (S : Finset E) (a : ℝ) (x : E → ℝ) :
    (len S a x)^2 = a^2 + ∑ i ∈ S, (x i)^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _)))

theorem cauchy (S : Finset E) (a b : ℝ) (x y : E → ℝ) :
    a*b + (∑ i ∈ S, x i * y i) ≤ len S a x * len S b y := by
  let X := √(∑ i ∈ S, (x i)^2)
  let Y := √(∑ i ∈ S, (y i)^2)
  have hx : X^2 = ∑ i ∈ S, (x i)^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hy : Y^2 = ∑ i ∈ S, (y i)^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hc : (∑ i ∈ S, x i * y i) ≤ X*Y := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, hx, hy]
    exact sum_mul_sq_le_sq_mul_sq S x y
  apply le_trans (add_le_add_right hc (a*b))
  apply le_of_sq_le_sq _ (mul_nonneg (len_nonneg _ _ _) (len_nonneg _ _ _))
  rw [mul_pow, len_sq, len_sq, ← hx, ← hy]
  linarith only [sq_nonneg (a*Y - b*X)]

theorem minkowski (S : Finset E) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (a b : ℝ) (x y : E → ℝ) :
    len S (u*a + v*b) (fun i => u*x i + v*y i) ≤ u * len S a x + v * len S b y := by
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hu (len_nonneg _ _ _))
    (mul_nonneg hv (len_nonneg _ _ _)))
  have he : (∑ i ∈ S, (u*x i + v*y i)^2) =
      u^2 * (∑ i ∈ S, (x i)^2) + 2*u*v * (∑ i ∈ S, x i * y i) +
      v^2 * (∑ i ∈ S, (y i)^2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [len_sq, he, add_sq (u * len S a x), mul_pow u, mul_pow v, len_sq, len_sq]
  linarith only [mul_le_mul_of_nonneg_left (cauchy S a b x y) (mul_nonneg hu hv)]

variable [DecidableEq E]

def diff (f : Finset E → ℝ) (O : Finset E) (i : E) : ℝ := f O - f (insert i O)

def integrand (I : ℝ → ℝ) (p : ℝ) (S : Finset E) (f : Finset E → ℝ) (O : Finset E) : ℝ :=
  len S (I (f O)) (fun i => 4/(1-p) * diff f O i)

omit [DecidableEq E] in
theorem avg_mix (S : Finset E) (p : ℝ) (f g : Finset E → ℝ) :
    avg S p (fun O => (1-p)*f O + p*g O) = (1-p) * avg S p f + p * avg S p g := by
  unfold avg
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem integrand_insert {I : ℝ → ℝ} (hI : Profile I) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {S : Finset E} {j : E} (hj : j ∉ S) {f : Finset E → ℝ}
    (hf : Antitone f) (hr : ∀ O, f O ∈ Set.Icc (0:ℝ) 1) (O : Finset E) :
    integrand I p S (fun U => (1-p)*f U + p*f (insert j U)) O ≤
    (1-p)*integrand I p (insert j S) f O + p*integrand I p (insert j S) f (insert j O) := by
  let x := fun i => 4/(1-p) * diff f O i
  let y := fun i => 4/(1-p) * diff f (insert j O) i
  let a := √((I (f O))^2 + (x j)^2)
  let b := I (f (insert j O))
  have ha : integrand I p (insert j S) f O = len S a x := by
    change len (insert j S) (I (f O)) x = _
    unfold len
    rw [sum_insert hj, show a^2 = (I (f O))^2 + (x j)^2 by
      exact Real.sq_sqrt (by positivity), add_assoc]
  have hb : integrand I p (insert j S) f (insert j O) = len S b y := by
    change len (insert j S) b y = _
    have hz : y j = 0 := by simp [y, diff]
    unfold len
    rw [sum_insert hj, hz, zero_pow (by decide : 2 ≠ 0), zero_add]
  let g := fun U => (1-p)*f U + p*f (insert j U)
  have he : (fun i => 4/(1-p) * diff g O i) = (fun i => (1-p)*x i + p*y i) := by
    funext i
    dsimp [diff, g, x, y]
    rw [insert_comm i j]
    ring
  rw [ha, hb]
  apply le_trans _ (minkowski S (sub_nonneg.mpr hp'.le) hp.le a b x y)
  change len S (I (g O)) (fun i => 4/(1-p) * diff g O i) ≤ _
  rw [he]
  have hr' : g O ∈ Set.Icc (0:ℝ) 1 := by
    have hu := sub_nonneg.mpr hp'.le
    constructor
    · exact add_nonneg (mul_nonneg hu (hr O).1) (mul_nonneg hp.le (hr _).1)
    · unfold g
      linarith only [mul_le_mul_of_nonneg_left (hr O).2 hu,
        mul_le_mul_of_nonneg_left (hr (insert j O)).2 hp.le]
  have hi : I (g O) ≤ (1-p)*a + p*b :=
    hI.bit p (f O) (f (insert j O)) hp hp' (hr _).1 (hf (subset_insert j O)) (hr O).2
  exact Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ (hI.nonneg _ hr') hi 2) _)

/-- Tensorization on the finite ground set. -/
theorem tensor {I : ℝ → ℝ} (hI : Profile I) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (S : Finset E) {f : Finset E → ℝ} (hf : Antitone f)
    (hr : ∀ O, f O ∈ Set.Icc (0:ℝ) 1) :
    I (avg S p f) ≤ avg S p (integrand I p S f) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [integrand, len, Real.sqrt_sq (hI.nonneg _ (hr ∅))]
  | @insert j S hj ih =>
    let g := fun U => (1-p)*f U + p*f (insert j U)
    have hq := sub_nonneg.mpr hp'.le
    have hg : Antitone g := fun _ _ h => add_le_add
      (mul_le_mul_of_nonneg_left (hf h) hq)
      (mul_le_mul_of_nonneg_left (hf (insert_subset_insert j h)) hp.le)
    have hr' : ∀ O, g O ∈ Set.Icc (0:ℝ) 1 := by
      intro O
      constructor
      · exact add_nonneg (mul_nonneg hq (hr O).1) (mul_nonneg hp.le (hr _).1)
      · unfold g
        linarith only [mul_le_mul_of_nonneg_left (hr O).2 hq,
          mul_le_mul_of_nonneg_left (hr (insert j O)).2 hp.le]
    rw [avg_insert hj, avg_insert hj, ← avg_mix, ← avg_mix]
    exact (ih hg hr').trans (avg_mono S hp.le hp'.le (integrand_insert hI hp hp' hj hf hr))

def drops (S : Finset E) (p : ℝ) (f : Finset E → ℝ) : ℝ :=
  avg S p (fun O => ∑ i ∈ S, diff f O i)

theorem drops_insert {j : E} {S : Finset E} (hj : j ∉ S) (p : ℝ) (f : Finset E → ℝ) :
    drops (insert j S) p f =
    (1-p)*(avg S p f - avg S p (fun O => f (insert j O)) + drops S p f) +
      p*drops S p (fun O => f (insert j O)) := by
  have he (O : Finset E) : (∑ i ∈ insert j S, diff f (insert j O) i) =
      (∑ i ∈ S, diff (fun O => f (insert j O)) O i) := by
    rw [sum_insert hj, show diff f (insert j O) j = 0 by simp [diff], zero_add]
    refine sum_congr rfl fun i _ => ?_
    unfold diff
    rw [insert_comm i j]
  unfold drops
  rw [avg_insert hj]
  congr 2
  · simp only [avg, sum_insert hj, diff, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  · simp only [he]

/-- Product-rule proof of Russo's identity for a decreasing real observable.
The identity itself applies to any real function. -/
theorem avg_derivative (S : Finset E) (p : ℝ) (hp : p < 1) (f : Finset E → ℝ) :
    HasDerivAt (fun q => avg S q f) (-drops S p f / (1-p)) p := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simpa [drops] using hasDerivAt_const p (f ∅)
  | @insert j S hj ih =>
    let g := fun O => f (insert j O)
    have h := ((((hasDerivAt_id p).const_sub 1).mul (ih f)).add
      ((hasDerivAt_id p).mul (ih g)))
    have hd : (1-p) ≠ 0 := (sub_pos.mpr hp).ne'
    rw [show (fun q => avg (insert j S) q f) =
      (fun q => (1-q)*avg S q f + q*avg S q g) from funext fun _ => avg_insert hj _ f,
      drops_insert hj]
    convert h using 1
    all_goals first | rfl | (simp only [id_eq, g]; field_simp; ring)

variable [Fintype E]

theorem iid_derivative (p : ℝ) (hp : p < 1) (f : Finset E → ℝ) :
    HasDerivAt (fun q => iid q f)
      (-iid p (fun O => ∑ i, diff f O i) / (1-p)) p := by
  simpa only [drops, avg, iid, mass, powerset_univ, card_univ] using
    avg_derivative univ p hp f

omit [Fintype E] [DecidableEq E] in
theorem indicator_range (A : Finset E → Prop) (O : Finset E) :
    indicatorOf A O ∈ Set.Icc (0:ℝ) 1 := by
  unfold indicatorOf
  split <;> norm_num

theorem event_diff (A : Finset E → Prop) (ha : Antitone A) (O : Finset E) (i : E) :
    diff (indicatorOf A) O i = if i ∈ pivots A O then 1 else 0 := by
  classical
  by_cases hi : i ∈ O
  · simp [diff, hi]
  by_cases h : A (insert i O)
  · have ho := ha (subset_insert i O) h
    simp [diff, indicatorOf, h, ho]
  by_cases ho : A O <;> simp [diff, indicatorOf, hi, h, ho]

theorem sum_diff (A : Finset E → Prop) (ha : Antitone A) (O : Finset E) :
    (∑ i, diff (indicatorOf A) O i) = ((pivots A O).card : ℝ) := by
  simp_rw [event_diff A ha]
  rw [sum_boole]
  simp

theorem event_len {I : ℝ → ℝ} (hI : Profile I) {p : ℝ} (hp : p < 1)
    (A : Finset E → Prop) (ha : Antitone A) (O : Finset E) :
    integrand I p univ (indicatorOf A) O = 4/(1-p) * √((pivots A O).card : ℝ) := by
  have he : I (indicatorOf A O) = 0 := by
    unfold indicatorOf
    split
    · exact hI.one
    · exact hI.zero
  have hd : (∑ i, (4/(1-p) * diff (indicatorOf A) O i)^2) =
      (4/(1-p))^2 * ((pivots A O).card : ℝ) := by
    rw [← sum_diff A ha, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [event_diff A ha]
    split <;> ring
  unfold integrand len
  rw [he, zero_pow (by decide : 2 ≠ 0), zero_add, hd, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (div_nonneg (by norm_num) (sub_nonneg.mpr hp.le))]

theorem pivotal_bound {L c : ℕ} (hL : 0 < L) (hc : c = 0 ∨ L ≤ c) :
    √(c : ℝ) ≤ (c : ℝ) / √(L : ℝ) := by
  rcases hc with rfl | hc
  · simp
  · rw [le_div_iff₀ (by positivity : 0 < √(L : ℝ))]
    have h := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr hc)
    exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans
      (le_of_eq (Real.mul_self_sqrt (Nat.cast_nonneg _)))

theorem differential {I : ℝ → ℝ} (hI : Profile I)
    (A : Finset E → Prop) (ha : Antitone A) (L : ℕ) (hL : 0 < L)
    (hpiv : ∀ O, (pivots A O).card = 0 ∨ L ≤ (pivots A O).card)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    I (iid p (indicatorOf A)) ≤
      -4 / √(L:ℝ) * deriv (fun q => iid q (indicatorOf A)) p := by
  have hf := ind_anti (A := A) (fun _ _ h => ha h)
  have ht := tensor hI hp hp' univ hf (indicator_range A)
  simp only [avg, powerset_univ, card_univ] at ht
  rw [(iid_derivative p hp' (indicatorOf A)).deriv]
  apply le_trans ht
  change iid p (integrand I p univ (indicatorOf A)) ≤ _
  have hq := sub_pos.mpr hp'
  have hmul {f : Finset E → ℝ} :
      -4 / √(L:ℝ) * (-iid p f / (1-p)) = iid p (fun O => 4 / (1-p) * (f O / √(L:ℝ))) := by
    unfold iid
    rw [neg_div, neg_div, neg_mul_neg, div_eq_mul_inv (∑ O, mass p O * f O), sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hmul]
  apply sum_le_sum
  intro O _
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp.le hp'.le O)
  dsimp only
  rw [event_len hI hp' A ha, sum_diff A ha]
  exact mul_le_mul_of_nonneg_left (pivotal_bound hL (hpiv O)) (by positivity)

end
end RM.Iso

