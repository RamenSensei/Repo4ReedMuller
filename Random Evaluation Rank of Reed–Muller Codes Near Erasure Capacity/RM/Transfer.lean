import RM.Sampling
import RM.Code
namespace RM
open Finset
noncomputable section
variable {E : Type} [Fintype E] {p : ℝ}

/-- Integrate a quadratic majorant after conditioning on the sample size. -/
theorem quadratic_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Finset E → ℝ)
    (a b c : ℝ) (h : ∀ j : ℕ, j ≤ Fintype.card E →
      c ≤ a * fixed j f + b * ((j:ℝ) - Fintype.card E*p)^2) :
    c ≤ a * iid p f + b * (Fintype.card E * p * (1-p)) := by
  rw [← variance E p, iid_layers p f]
  unfold iid
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  calc
    c = ∑ O : Finset E, mass p O * c := by rw [← sum_mul, mass_sum, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun O _ => ?_
      dsimp
      convert mul_le_mul_of_nonneg_left (h O.card (card_le_univ O)) (mass_nonneg hp hp' O)
        using 1
      ring

theorem fixed_anti {i j : ℕ} (h : i ≤ j) (hj : j ≤ Fintype.card E)
    {f : Finset E → ℝ} (ha : Antitone f) : fixed j f ≤ fixed i f := by
  have hb : fixed i (fun S => - f S) ≤ fixed j (fun S => - f S) :=
    layers h hj fun S T _ _ hst => neg_le_neg (ha hst)
  simpa only [fixed, sum_neg_distrib, neg_div, neg_le_neg_iff] using hb

/-- Fixed-size sampling of an antitone event. The margin is measured in
numbers of observations. The factor 2 follows from the actual variance. -/
theorem transfer_event {k : ℕ} (hk : k ≤ Fintype.card E) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f : Finset E → ℝ} (hf : ∀ O, 0 ≤ f O) (ha : Antitone f)
    (hd : Fintype.card E * p < k)
    (hv : 2 * (Fintype.card E * p * (1-p)) ≤ ((k:ℝ)-Fintype.card E*p)^2) :
    fixed k f ≤ 2 * iid p f := by
  let d := (k:ℝ) - Fintype.card E*p
  have hd' : 0 < d := sub_pos.mpr hd
  have hpos : 0 < d^2 := by positivity
  have h := quadratic_bound hp hp' f (d^2) (fixed k f) (d^2 * fixed k f) (by
    intro j hj
    rcases le_total j k with hjk | hjk
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (fixed_anti hjk hk ha) hpos.le)
        (mul_nonneg (fixed_nonneg hf) (sq_nonneg _))
    · have ht : d ≤ (j:ℝ) - Fintype.card E * p := sub_le_sub (by exact_mod_cast hjk) le_rfl
      rw [mul_comm (d^2) (fixed k f)]
      exact le_add_of_nonneg_of_le (mul_nonneg hpos.le (fixed_nonneg hf))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd'.le ht 2) (fixed_nonneg hf)))
  apply le_of_mul_le_mul_left _ hpos
  have hu := mul_le_mul_of_nonneg_left hv (fixed_nonneg (k:=k) hf)
  dsimp [d] at *
  linarith only [h, hu]

/-- At the critical count the one-sided loss is at most sqrt(n)/2. -/
theorem transfer_mean {k : ℕ} (hk : k ≤ Fintype.card E)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 0 < (Fintype.card E:ℝ))
    (hmean : Fintype.card E * p = k)
    {f : Finset E → ℝ} (ha : Antitone f)
    (hl : ∀ S T, S ⊆ T → f S ≤ f T + ((T.card:ℝ) - S.card)) :
    fixed k f ≤ iid p f + Real.sqrt (Fintype.card E) / 2 := by
  let t := Real.sqrt (Fintype.card E)
  have ht : 0 < t := Real.sqrt_pos.mpr hn
  have ht2 : t^2 = (Fintype.card E:ℝ) := Real.sq_sqrt hn.le
  have h := quadratic_bound hp hp' f t 1 (t * fixed k f - t^2/4) (by
    intro j hj
    rw [hmean, one_mul]
    rcases le_total j k with hjk | hjk
    · have hkj := fixed_anti hjk hk ha
      linarith only [mul_le_mul_of_nonneg_left hkj ht.le, sq_nonneg t, sq_nonneg ((j:ℝ)-k)]
    · have hkj : fixed k f ≤ fixed j f + ((j:ℝ)-k) := by
        rw [← fixed_add_const hj]
        exact layers hjk hj fun S T hs ht' hst => by simpa [hs,ht'] using hl S T hst
      linarith only [mul_le_mul_of_nonneg_left hkj ht.le, sq_nonneg ((j:ℝ)-k-t/2)])
  apply le_of_mul_le_mul_left _ ht
  change t * fixed k f ≤ t * (iid p f + t / 2)
  linarith only [ht2, h, mul_nonneg hn.le (sq_nonneg (p-1/2))]

end
end RM
