import RM.IsoTail
import RM.Profile

/-! A high initial probability is handled using the logarithm of the
complement. The second half of the same shift uses the threshold below
one half. All pivotal counts here refer only to absent coordinates. -/
namespace RM.Iso
open Real Pivotal Set
noncomputable section

/-- On the upper half of the interval the profile is at least one sixth
of the distance to one. -/
theorem shape_lower_complement {x : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    (1-x)/6 ≤ x * (√(1 - log x) - 1) := by
  have hh : 1 + (1-x)/3 ≤ √(1 - log x) := by
    apply Real.le_sqrt_of_sq_le
    have hpos : 0 < x := by linarith only [hx]
    linarith only [Real.log_le_sub_one_of_pos hpos, hx',
      mul_nonneg hpos.le (sub_nonneg.mpr hx')]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ x by linarith only [hx]),
    mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hx')]

private theorem complement_speed {x t s : ℝ} (hx : 1/2 ≤ x) (hx' : x < 1) (hs : 0 < s)
    (ht : x * (√(1 - log x) - 1) ≤ -4 / s * t) :
    s/24 ≤ -t/(1-x) := by
  rw [le_div_iff₀ (sub_pos.mpr hx')]
  have h := (shape_lower_complement hx hx'.le).trans ht
  rw [div_mul_eq_mul_div] at h
  linarith only [(le_div_iff₀ hs).mp h]

variable {E : Type} [Fintype E] [DecidableEq E]

/-- First half of the shift. The endpoint s = 0 and zero-probability
events are included. No nondegeneracy condition on the event is needed. -/
theorem discard_half (A : Finset E → Prop) (ha : Antitone A) (L : ℕ) (hL : 0 < L)
    (hpiv : ∀ O, (pivots A O).card = 0 ∨ L ≤ (pivots A O).card)
    {s Δ b : ℝ} (hs : 0 ≤ s) (hΔ : 0 ≤ Δ) (hsΔ : s + Δ ≤ 1)
    (hb : 0 < b) (hlog : log (1/b) ≤ Δ * √(L:ℝ) / 48)
    (hstart : iid s (indicatorOf A) ≤ 1-b) :
    iid (s + Δ/2) (indicatorOf A) ≤ 1/2 := by
  let g := fun u => iid u (indicatorOf A)
  change g s ≤ 1-b at hstart
  change g (s+Δ/2) ≤ 1/2
  have hb' : b ≤ 1 - g s := by linarith only [hstart]
  have hl := Real.log_le_log hb hb'
  rw [one_div, Real.log_inv] at hlog
  by_contra! hbad
  have hu : s+Δ/2 ≤ 1 := by linarith only [hΔ,hsΔ]
  have hr (q : ℝ) (hq : q ∈ Icc s (s+Δ/2)) : 1/2 < g q ∧ g q < 1 := by
    exact ⟨hbad.trans_le (iid_decreases ha (hs.trans hq.1) hq.2 hu),
      (iid_decreases ha hs hq.1 (hq.2.trans hu)).trans_lt (by linarith only [hstart,hb])⟩
  have htop : log (1 - g (s+Δ/2)) < 0 :=
    Real.log_neg (sub_pos.mpr (hr _ ⟨by linarith only [hΔ],le_rfl⟩).2)
      (by linarith only [hbad])
  rcases hΔ.eq_or_lt with he | hpos
  · rw [← he, zero_div, add_zero] at htop
    rw [← he, zero_mul] at hlog
    linarith only [htop, hl, hlog]
  let H := fun q => log (1 - g q)
  let D := fun q => -deriv g q / (1 - g q)
  have hc : ContinuousOn H (Icc s (s+Δ/2)) := by
    have hcont : Continuous g := iid_continuous (indicatorOf A)
    have h1 : ContinuousOn (fun q => 1 - g q) (Icc s (s+Δ/2)) :=
      continuousOn_const.sub hcont.continuousOn
    exact h1.log (fun q hq => (sub_pos.mpr (hr q hq).2).ne')
  have hd (q : ℝ) (hq : q ∈ Ioo s (s+Δ/2)) : HasDerivAt H (D q) q := by
    have hdg : DifferentiableAt ℝ g q :=
      (iid_derivative q (hq.2.trans_le hu) (indicatorOf A)).differentiableAt
    have hh := hr q (Ioo_subset_Icc_self hq)
    exact (hdg.hasDerivAt.const_sub 1).log (sub_pos.mpr hh.2).ne'
  have hhalf : 0 < Δ/2 := by positivity
  obtain ⟨q,hq,hde⟩ := exists_hasDerivAt_eq_slope H D (lt_add_of_pos_right _ hhalf) hc hd
  have hdf := differential rootProfile A ha L hL hpiv q (hs.trans_lt hq.1) (hq.2.trans_le hu)
  obtain ⟨hlo,hhi⟩ := hr q (Ioo_subset_Icc_self hq)
  have hspeed : √(L:ℝ)/24 ≤ D q := complement_speed hlo.le hhi (by positivity) hdf
  rw [hde, add_sub_cancel_left] at hspeed
  have hdif := (le_div_iff₀ hhalf).mp hspeed
  unfold H at hdif
  linarith only [hdif, hlog, hl, htop]

theorem discard (A : Finset E → Prop) (ha : Antitone A) (L : ℕ) (hL : 0 < L)
    (hpiv : ∀ O, (pivots A O).card = 0 ∨ L ≤ (pivots A O).card)
    {s Δ b : ℝ} (hs : 0 ≤ s) (hΔ : 0 ≤ Δ) (hsΔ : s + Δ ≤ 1)
    (hb : 0 < b) (hlog : log (1/b) ≤ Δ * √(L:ℝ) / 48)
    (hstart : iid s (indicatorOf A) ≤ 1-b) :
    iid (s + Δ) (indicatorOf A) ≤ exp (-(L:ℝ) * Δ^2 / 6400) := by
  have hh := discard_half A ha L hL hpiv hs hΔ hsΔ hb hlog hstart
  have h := integrated rootProfile E A ha L hL hpiv (s+Δ/2) (Δ/2)
    (by linarith only [hs,hΔ]) (by positivity) (by linarith only [hsΔ]) hh
  rwa [show s + Δ/2 + Δ/2 = s + Δ by ring,
    show -(L:ℝ) * (Δ/2)^2 / 1600 = -(L:ℝ) * Δ^2 / 6400 by ring] at h

/-- The probability increment used in the coarse estimate. -/
def discardShift (m t : ℕ) : ℝ := 128 * (m:ℝ) / √((2:ℝ)^t)

theorem shift_eq (m t : ℕ) :
    discardShift m t = 128 * (m:ℝ) * (2:ℝ)^(-((t:ℝ)/2)) := by
  rw [Real.rpow_neg (by norm_num), show (t:ℝ)/2 = t * (1/2:ℝ) by ring,
      Real.rpow_natCast_mul (by norm_num), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  rfl

theorem shift_length (m t : ℕ) :
    (m:ℝ) ≤ discardShift m t * √((2:ℝ)^(t+1)) / 48 := by
  have hh : √((2:ℝ)^t) ≤ √((2:ℝ)^(t+1)) := by
    apply Real.sqrt_le_sqrt
    rw [pow_succ]
    linarith only [show 0 ≤ (2:ℝ)^t by positivity]
  have hd : 0 ≤ discardShift m t := by unfold discardShift; positivity
  have he : discardShift m t * √((2:ℝ)^t) = 128 * (m:ℝ) :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh hd, he, Nat.cast_nonneg (α:=ℝ) m]

theorem shift_exponent (m t : ℕ) :
    -((2:ℝ)^(t+1)) * (discardShift m t)^2 / 6400 ≤ -4 * (m:ℝ)^2 := by
  unfold discardShift
  rw [div_pow, Real.sq_sqrt (by positivity), pow_succ]
  have he : (0:ℝ) < 2^t := by positivity
  field_simp
  nlinarith only [sq_nonneg (m:ℝ)]

def boundary (p : ℝ) : ℝ := p^(454/1000 : ℝ) / 100

/-- A direct logarithmic bound for the actual cutoff b_*.
It holds without invoking asymptotic notation. -/
theorem boundary_log {m : ℕ} (hm : 100 ≤ m) {p : ℝ} (hp : 0 < p)
    (hlogp : -log p / log 2 ≤ 22/1000000 * (m:ℝ)) :
    log (1 / boundary p) ≤ (m:ℝ) := by
  have h1 := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hlogp
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h100 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)
  have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
  unfold boundary
  rw [one_div, Real.log_inv, Real.log_div (by positivity) (by norm_num), Real.log_rpow hp]
  linarith only [h1, h100, hm', mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) m)]

/-- Discarded marks for any pair of binary codes on an embedded subset
of a cube with the stated degree-raising property. -/
theorem discard_mark {H Hplus : Code E} {d : ℕ} (coord : E → Point d)
    (hinj : Function.Injective coord) (m t : ℕ)
    (hprod : ∀ w ∈ H, ∀ I : Point d, I.card ≤ t → restrictMono coord I w ∈ Hplus)
    (i : E) {s b : ℝ} (hs : 0 ≤ s) (hshift : s + discardShift m t ≤ 1)
    (hb : 0 < b) (hlog : log (1/b) ≤ m)
    (hstart : iid s (indicatorOf (mark H Hplus i)) ≤ 1-b) :
    iid (s + discardShift m t) (indicatorOf (mark H Hplus i)) ≤ exp (-4 * (m:ℝ)^2) := by
  have hpiv (O : Finset E) := mark_pivots coord hinj t hprod O i
  have hlength : log (1/b) ≤ discardShift m t * √(((2^(t+1):ℕ):ℝ)) / 48 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hlog.trans (shift_length m t)
  have h := discard (mark H Hplus i) (fun _ _ h => mark_anti H Hplus i h)
    (2^(t+1)) (by positivity) hpiv hs (by unfold discardShift; positivity)
    hshift hb hlength hstart
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.trans (Real.exp_le_exp.mpr (shift_exponent m t))

theorem discard_at_boundary {H Hplus : Code E} {d m : ℕ} (coord : E → Point d)
    (hinj : Function.Injective coord) (hm : 100 ≤ m) (t : ℕ)
    (hprod : ∀ w ∈ H, ∀ I : Point d, I.card ≤ t → restrictMono coord I w ∈ Hplus)
    (i : E) {p s : ℝ} (hp : 0 < p) (hlogp : -log p / log 2 ≤ 22/1000000 * (m:ℝ))
    (hs : 0 ≤ s) (hshift : s + discardShift m t ≤ 1)
    (hstart : iid s (indicatorOf (mark H Hplus i)) ≤ 1 - boundary p) :
    iid (s + discardShift m t) (indicatorOf (mark H Hplus i)) ≤ exp (-4 * (m:ℝ)^2) :=
  discard_mark coord hinj m t hprod i hs hshift (by unfold boundary; positivity)
    (boundary_log hm hp hlogp) hstart

end
end RM.Iso

