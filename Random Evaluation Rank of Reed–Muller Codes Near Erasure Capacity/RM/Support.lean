import RM.Pivotal
import RM.SignedBridge
import RM.Events

/-!
Comparison between two observation probabilities on a finite ground set.
Splitting off one coordinate at a time avoids assumptions about derivatives
or division by the erasure probability. This includes both endpoints.
-/
namespace RM
open Finset
noncomputable section
namespace Support
variable {E : Type} [DecidableEq E]

def avg (S : Finset E) (p : ℝ) (f : Finset E → ℝ) : ℝ :=
  ∑ O ∈ S.powerset, p^O.card * (1-p)^(S.card - O.card) * f O

omit [DecidableEq E] in
@[simp] theorem avg_empty (p : ℝ) (f : Finset E → ℝ) : avg ∅ p f = f ∅ := by
  simp [avg]

theorem avg_insert {j : E} {S : Finset E} (hj : j ∉ S) (p : ℝ) (f : Finset E → ℝ) :
    avg (insert j S) p f =
      (1-p) * avg S p f + p * avg S p (fun O => f (insert j O)) := by
  unfold avg
  rw [sum_powerset_insert hj, card_insert_of_notMem hj, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun O ho => ?_
    have hl := card_le_card (mem_powerset.mp ho)
    rw [show S.card + 1 - O.card = S.card - O.card + 1 by omega, pow_succ]
    ring
  · refine sum_congr rfl fun O ho => ?_
    have hn := notMem_mono (mem_powerset.mp ho) hj
    rw [card_insert_of_notMem hn, Nat.add_sub_add_right, pow_succ]
    ring

omit [DecidableEq E] in
theorem avg_mono (S : Finset E) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g : Finset E → ℝ} (h : ∀ O, f O ≤ g O) :
    avg S p f ≤ avg S p g := by
  refine sum_le_sum fun O _ => mul_le_mul_of_nonneg_left (h O) ?_
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

theorem avg_anti (S : Finset E) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    {f : Finset E → ℝ} (hf : Antitone f) : avg S q f ≤ avg S p f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j S hj ih =>
    let f' := fun O : Finset E => f (insert j O)
    have h' : Antitone f' := fun _ _ h => hf (insert_subset_insert j h)
    have hu : avg S p f' ≤ avg S p f :=
      avg_mono S hp (hpq.trans hq) (fun O => hf (subset_insert j O))
    rw [avg_insert hj, avg_insert hj]
    change (1-q) * avg S q f + q * avg S q f' ≤ (1-p) * avg S p f + p * avg S p f'
    linarith only [mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left (ih h') (hp.trans hpq),
      mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hpq)]

theorem pivot_avg (S : Finset E) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    {f g : Finset E → ℝ} (hg : Antitone g) {j : E} (hj : j ∉ S)
    (h : ∀ O, g O ≤ f O - f (insert j O)) :
    avg (insert j S) q g ≤
      (1-q) * (avg S p f - avg S p (fun O => f (insert j O))) := by
  have hc : avg S q (fun O => g (insert j O)) ≤ avg S q (fun _ => 0) := by
    refine avg_mono S (hp.trans hpq) hq fun O => ?_
    simpa only [insert_idem, sub_self] using h (insert j O)
  have he : avg S q (fun _ => (0:ℝ)) = 0 := by simp [avg]
  rw [he] at hc
  have hs : avg S q g ≤ avg S p (fun O => f O - f (insert j O)) :=
    (avg_anti S hp hpq hq hg).trans (avg_mono S hp (hpq.trans hq) h)
  have hd : avg S p (fun O => f O - f (insert j O)) =
      avg S p f - avg S p (fun O => f (insert j O)) := by
    simp only [avg, mul_sub, sum_sub_distrib]
  rw [hd] at hs
  rw [avg_insert hj]
  linarith only [mul_le_mul_of_nonneg_left hc (hp.trans hpq),
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hq)]

/-- A finite-difference inequality for decreasing influences.
At each step we expose the added coordinate with bias q. The gain from
switching that coordinate from p to q pays for its contribution. -/
theorem finite_difference (S : Finset E) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    {f : Finset E → ℝ} {g : E → Finset E → ℝ} (hg : ∀ i, Antitone (g i))
    (h : ∀ i O, g i O ≤ f O - f (insert i O)) :
    (q-p) * (∑ i ∈ S, avg S q (g i)) ≤ (1-q) * (avg S p f - avg S q f) := by
  induction S using Finset.induction_on generalizing f g with
  | empty => simp
  | @insert j S hj ih =>
    let f' := fun O : Finset E => f (insert j O)
    let g' := fun i (O : Finset E) => g i (insert j O)
    have hg' : ∀ i, Antitone (g' i) := fun i _ _ hs => hg i (insert_subset_insert j hs)
    have h' : ∀ i O, g' i O ≤ f' O - f' (insert i O) := by
      intro i O
      unfold f' g'
      rw [insert_comm j i]
      exact h i (insert j O)
    have hs : (∑ i ∈ S, avg (insert j S) q (g i)) =
        (1-q) * (∑ i ∈ S, avg S q (g i)) + q * (∑ i ∈ S, avg S q (g' i)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => avg_insert hj q (g i)
    have hj' : avg (insert j S) q (g j) ≤ (1-q) * (avg S p f - avg S p f') :=
      pivot_avg S hp hpq hq (hg j) hj (h j)
    rw [sum_insert hj, hs, avg_insert hj p f, avg_insert hj q f]
    change _ ≤ (1-q) * ((1-p) * avg S p f + p * avg S p f' -
      ((1-q) * avg S q f + q * avg S q f'))
    linarith only [mul_le_mul_of_nonneg_left (ih hg h) (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left (ih hg' h') (hp.trans hpq),
      mul_le_mul_of_nonneg_left hj' (sub_nonneg.mpr hpq)]

theorem iid_difference [Fintype E] {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    {f : Finset E → ℝ} {g : E → Finset E → ℝ} (hg : ∀ i, Antitone (g i))
    (h : ∀ i O, g i O ≤ f O - f (insert i O)) :
    (q-p) * (∑ i, iid q (g i)) ≤ (1-q) * (iid p f - iid q f) := by
  simpa only [avg, powerset_univ, card_univ, iid, mass] using
    finite_difference univ hp hpq hq hg h

end Support

open Pivotal

/-- An active site contributes one independent equation when inserted. -/
theorem active_defect_drop {m r : ℕ} (i : Point m) (O : Finset (Point m)) :
    indicatorOf (fun S => active (rm m r) S i) O ≤ mean m r O - mean m r (insert i O) := by
  have he : LinearMap.ker (test r (insert i O)) ≤ LinearMap.ker (test r O) :=
    fun a ha => mem_test_ker.mpr fun x hx => mem_test_ker.mp ha x (mem_insert_of_mem hx)
  unfold indicatorOf mean
  split
  next h =>
    obtain ⟨w,⟨hw,hwO⟩,hi⟩ := h
    obtain ⟨a,rfl⟩ := mem_rm.mp hw
    have hh : LinearMap.ker (test r (insert i O)) < LinearMap.ker (test r O) := by
      exact lt_of_le_not_ge he (fun hn =>
        hi (mem_test_ker.mp (hn (mem_test_ker.mpr hwO)) i (mem_insert_self _ _)))
    have hd : defect r (insert i O) + 1 ≤ defect r O :=
      Submodule.finrank_lt_finrank_of_lt hh
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hd
  next =>
    exact sub_nonneg.mpr (by exact_mod_cast defect_anti r (subset_insert i O))

theorem active_antitone (m r : ℕ) (i : Point m) :
    Antitone (indicatorOf (fun S => active (rm m r) S i)) := by
  apply ind_anti
  rintro S T h ⟨w,⟨hw,hT⟩,hi⟩
  exact ⟨w,⟨hw,fun x hx => hT x (h hx)⟩,hi⟩

theorem support_difference (m r : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (q-p) * (∑ i, iid q (indicatorOf (fun O => active (rm m r) O i))) ≤
      (1-q) * (iid p (mean m r) - iid q (mean m r)) :=
  Support.iid_difference hp hpq hq (active_antitone m r) (active_defect_drop (m:=m) (r:=r))

theorem support_bound (m r : ℕ) {v : ℝ} (hv : 0 ≤ v) (hq : rate m r + v ≤ 1) :
    v * (∑ i, iid (rate m r + v) (indicatorOf (fun O => active (rm m r) O i))) ≤
      (1 - (rate m r + v)) * iid (rate m r) (mean m r) := by
  have hp := (rate_mem m r).1
  have h := support_difference m r hp (le_add_of_nonneg_right hv) hq
  rw [add_sub_cancel_left] at h
  have hn : 0 ≤ iid (rate m r + v) (mean m r) :=
    sum_nonneg fun O _ => mul_nonneg (mass_nonneg (add_nonneg hp hv) hq O) (Nat.cast_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hn) (sub_nonneg.mpr hq))

end
end RM

