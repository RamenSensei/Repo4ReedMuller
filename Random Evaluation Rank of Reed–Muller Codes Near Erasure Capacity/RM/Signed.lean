import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar comparison for puncturing fibers.

All lengths in this file are measured in units of one fiber. The input
rank inequality, the existence of a suitable sequence of punctures and
the two bounds for the terminal code are explicit hypotheses.
-/

noncomputable section
namespace RM.Signed
open Real

/-- Scalar smooth maximum at unit width. -/
def soft (v : ℝ) : ℝ := log (1 + exp v)

/-- Slope of the smooth maximum. -/
def slope (v : ℝ) : ℝ := exp v / (1 + exp v)

/-- Entropy at the slope, with natural logarithms. -/
def ent (v : ℝ) : ℝ := soft v - slope v * v

def psi (R w p : ℝ) : ℝ := w * soft ((p - R) / w)

theorem slope_pos (v : ℝ) : 0 < slope v := by
  unfold slope
  positivity

theorem soft_pos (v : ℝ) : 0 < soft v :=
  Real.log_pos (by linarith [Real.exp_pos v])

theorem soft_flip (v : ℝ) : soft (-v) = soft v - v := by
  unfold soft
  rw [Real.exp_neg, show 1 + (exp v)⁻¹ = (1 + exp v) / exp v by
    field_simp
    ring]
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp]

theorem psi_flip {R w p : ℝ} (hw : 0 < w) :
    psi (1 - R) w (1 - p) = psi R w p - (p - R) := by
  unfold psi
  rw [show (1 - p - (1 - R)) / w = -((p - R) / w) by ring, soft_flip]
  field_simp

/-- The nonnegative log odds in the chosen orientation. -/
theorem signed_log_odds {v : ℝ} (hs : slope v ≤ 1 / 2) :
    0 ≤ -v ∧ -v = log ((1 - slope v) / slope v) := by
  have he : 0 < exp v := Real.exp_pos v
  constructor
  · have hh := (div_le_iff₀ (by positivity : 0 < 1 + exp v)).mp hs
    have hv := Real.exp_le_one_iff.mp (by linarith : exp v ≤ 1)
    exact neg_nonneg.mpr hv
  · have h : (1 - slope v) / slope v = exp (-v) := by
      unfold slope
      rw [Real.exp_neg]
      field_simp
      ring
    rw [h, Real.log_exp]

theorem ent_bounds {m v : ℝ} (hm : 2 ≤ m) (hv : -m ≤ v) (hv' : v ≤ 0) :
    slope v ≤ ent v ∧ ent v ≤ 2 * m * slope v := by
  have he := Real.exp_pos v
  have hd : 0 < 1 + exp v := by positivity
  have hs := slope_pos v
  have h := Real.one_sub_inv_le_log_of_pos hd
  have hl : slope v ≤ soft v := by
    apply le_trans _ h
    unfold slope
    field_simp
    linarith
  have hu : soft v ≤ 2 * slope v := by
    apply le_trans (Real.log_le_sub_one_of_pos hd)
    unfold slope
    have hc : exp v ≤ 1 := Real.exp_le_one_iff.mpr hv'
    field_simp
    nlinarith
  unfold ent
  constructor
  · linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hv']
  · linarith [mul_le_mul_of_nonneg_left hv hs.le, mul_le_mul_of_nonneg_right hm hs.le]

/-- Difference of logarithms, before the exponential remainder estimate. -/
theorem soft_change (v t : ℝ) :
    soft (v + t) - soft v = log (1 + slope v * (exp t - 1)) := by
  unfold soft slope
  rw [← Real.log_div (by positivity) (by positivity), Real.exp_add]
  congr 1
  field_simp
  ring

theorem soft_upper (v t : ℝ) (ht : |t| ≤ 1) :
    soft (v + t) - soft v ≤ slope v * (t + t^2) := by
  have hq : 0 < 1 + slope v * (exp t - 1) := by
    unfold slope
    field_simp
    nlinarith [Real.exp_pos v, Real.exp_pos t,
      mul_pos (Real.exp_pos v) (Real.exp_pos t)]
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ht)
  rw [soft_change]
  apply le_trans (Real.log_le_sub_one_of_pos hq)
  rw [add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (by linarith) (slope_pos v).le

theorem scaled_displacement {R R' w w' p : ℝ} (hw : 0 < w) (hw' : 0 < w') :
    w' * ((p - R') / w' - (p - R) / w)
      = -((R' - R) + (p - R) / w * (w' - w)) := by
  field_simp
  ring

/-- One step of the smooth majorant with either sign of the width change. -/
theorem smooth_change {R R' w w' p v t : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (hv : v = (p - R) / w) (ht : t = (p - R') / w' - v) (ht' : |t| ≤ 1) :
    psi R' w' p - psi R w p ≤
      -slope v * (R' - R) + ent v * (w' - w) + w' * slope v * t^2 := by
  have hsum : (p - R') / w' = v + t := by linarith
  have hdisp : w' * t = -((R' - R) + v * (w' - w)) := by
    rw [ht, hv]
    exact scaled_displacement hw hw'
  unfold psi ent
  rw [hsum, ← hv]
  linarith only [mul_le_mul_of_nonneg_left (soft_upper v t ht') hw'.le,
    congrArg (fun z => slope v * z) hdisp]

/-- Inputs for one eligible deletion. Here n counts the remaining fibers
*after* deletion. The normalized rank loss uses an explicit allowance
s τ in place of its asymptotic error o(s τ). -/
structure Step (m M n R R' w w' p L κ τ z x x' : ℝ) : Prop where
  m_min : 2 ≤ m
  M_pos : 0 < M
  n_min : M / 2 ≤ n
  n_max : n ≤ M
  w_pos : 0 < w
  w'_pos : 0 < w'
  scale : 100 * m ^ 2 ≤ M * w' * τ
  τ_pos : 0 < τ
  τ_max : τ ≤ 1
  rate_bound : |R - L| ≤ 1
  gain_min : 0 ≤ κ * L
  gain_max : κ * L ≤ 1
  rate : n * (R' - R) = R - L
  width : M * (w' - w) = κ * L / (100 * m) - 8 * τ
  contact : -m ≤ (p - R) / w ∧ (p - R) / w ≤ 0
  coeff : 0 ≤ p - (1 + κ) * L ∧ p - (1 + κ) * L ≤ 1
  eligible : z ≤ (1 + τ) * slope ((p - R) / w)
  rank : (n + 1) * x - n * x' ≤ (p - (1 + κ) * L) * z + slope ((p - R) / w) * τ

variable {m M n R R' w w' p L κ τ z x x' : ℝ}

theorem Step.n_pos (a : Step m M n R R' w w' p L κ τ z x x') : 0 < n := by
  linarith only [a.n_min, a.M_pos]

theorem Step.increment_bounds (a : Step m M n R R' w w' p L κ τ z x x') :
    |M * (R' - R)| ≤ 2 ∧ |M * (w' - w)| ≤ 8 := by
  have hm : 0 < m := by linarith only [a.m_min]
  constructor
  · have h := a.rate_bound
    rw [← a.rate, abs_mul, abs_of_pos a.n_pos] at h
    rw [abs_mul, abs_of_pos a.M_pos]
    linarith only [h, mul_le_mul_of_nonneg_right a.n_min (abs_nonneg (R' - R))]
  · have h0 := div_nonneg a.gain_min (by positivity : 0 ≤ 100 * m)
    have h1 : κ * L / (100 * m) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 100 * m)).mpr
      linarith only [a.m_min, a.gain_max]
    rw [a.width]
    exact abs_le.mpr ⟨by linarith only [h0, a.τ_max], by linarith only [h1, a.τ_pos]⟩

theorem Step.error (a : Step m M n R R' w w' p L κ τ z x x')
    {v t : ℝ} (hv : v = (p - R) / w) (ht : t = (p - R') / w' - v) :
    |t| ≤ 1 ∧ n * w' * t ^ 2 ≤ τ := by
  have hD := mul_pos a.M_pos a.w'_pos
  have hdisp : M * w' * t = -(M * (R' - R) + v * (M * (w' - w))) := by
    rw [ht, hv, mul_assoc M w', scaled_displacement a.w_pos a.w'_pos]
    ring
  have hvm : |v| ≤ m := abs_le.mpr (by rw [hv]; exact ⟨a.contact.1,
    by linarith only [a.contact.2, a.m_min]⟩)
  obtain ⟨hR, hw⟩ := a.increment_bounds
  have hb : |M * w' * t| ≤ 10 * m := by
    rw [hdisp, abs_neg]
    apply (abs_add_le _ _).trans
    rw [abs_mul v]
    have h := mul_le_mul hvm hw (abs_nonneg _) (by linarith only [a.m_min])
    linarith only [hR, h, a.m_min]
  constructor
  · rw [abs_mul, abs_of_pos hD] at hb
    apply (mul_le_mul_iff_right₀ hD).mp
    have hu := mul_le_mul_of_nonneg_left a.τ_max hD.le
    have hm : 10 * m ≤ 100 * m ^ 2 := by nlinarith only [a.m_min]
    linarith only [hm, hu, hb, a.scale]
  · have hs := (sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2)
    have hd : M * w' * t ^ 2 ≤ τ := by
      apply (mul_le_mul_iff_right₀ hD).mp
      linarith only [hs, a.scale]
    have h := mul_le_mul_of_nonneg_right a.n_max a.w'_pos.le
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg t)).trans hd

/-- Separate the two terms in the signed change of width.
The factor n/M is used with opposite inequalities. -/
theorem Step.entropy_cost (a : Step m M n R R' w w' p L κ τ z x x')
    {v : ℝ} (hv : v = (p - R) / w) :
    n * ent v * (w' - w) ≤ slope v * (κ * L) - 4 * slope v * τ := by
  have hm : 0 < m := by linarith only [a.m_min]
  obtain ⟨hl, hu⟩ := ent_bounds a.m_min (hv ▸ a.contact.1 : -m ≤ v)
    (hv ▸ a.contact.2 : v ≤ 0)
  have hs := slope_pos v
  have he := hs.le.trans hl
  have hlow : M * slope v / 2 ≤ n * ent v := by
    have h := mul_le_mul a.n_min hl hs.le a.n_pos.le
    linarith only [h]
  have hhigh : n * ent v ≤ M * (100 * m * slope v) := by
    apply mul_le_mul a.n_max _ he a.M_pos.le
    linarith only [hu, mul_pos hm hs]
  have hc : n * ent v * (κ * L / (100 * m)) ≤ M * (slope v * (κ * L)) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 100 * m)).mpr
    linarith only [mul_le_mul_of_nonneg_right hhigh a.gain_min]
  apply (mul_le_mul_iff_right₀ a.M_pos).mp
  rw [show M * (n * ent v * (w' - w)) = n * ent v * (M * (w' - w)) by ring, a.width]
  linarith only [hc, mul_le_mul_of_nonneg_right hlow a.τ_pos.le]

/-- Eligibility controls the positive coefficient in the loss term. -/
theorem Step.loss (a : Step m M n R R' w w' p L κ τ z x x')
    {v : ℝ} (hv : v = (p - R) / w) :
    (n + 1) * x - n * x' ≤ (p - (1 + κ) * L) * slope v + 2 * slope v * τ := by
  rw [hv]
  have h := mul_le_mul_of_nonneg_left a.eligible a.coeff.1
  have hc := mul_le_mul_of_nonneg_right a.coeff.2
    (mul_pos (slope_pos ((p - R) / w)) a.τ_pos).le
  linarith only [a.rank, h, hc]

theorem Step.majorant (a : Step m M n R R' w w' p L κ τ z x x')
    {v : ℝ} (hv : v = (p - R) / w) :
    n * (psi R' w' p - psi R w p) ≤
      -slope v * (R - L) + slope v * (κ * L) - 3 * slope v * τ := by
  let t := (p - R') / w' - v
  obtain ⟨ht, he⟩ := a.error hv (show t = _ from rfl)
  have hc := smooth_change a.w_pos a.w'_pos hv (show t = _ from rfl) ht
  have hr : n * (R' - R) * slope v = (R - L) * slope v := by rw [a.rate]
  linarith only [hr, a.entropy_cost hv,
    mul_le_mul_of_nonneg_left hc a.n_pos.le, mul_le_mul_of_nonneg_right he (slope_pos v).le]

/-- The comparison improves for every eligible step, even when w' < w. -/
theorem Step.improves (a : Step m M n R R' w w' p L κ τ z x x') :
    (n + 1) * (x - psi R w p) < n * (x' - psi R' w' p) := by
  let v := (p - R) / w
  have hv : v = (p - R) / w := rfl
  have hh : 0 ≤ psi R w p + slope v * (R - p) := by
    have h := (slope_pos v).le.trans (ent_bounds a.m_min a.contact.1 a.contact.2).1
    have hpsi : psi R w p + slope v * (R - p) = w * ent v := by
      unfold psi ent
      rw [← hv, mul_sub w _ _, mul_left_comm w (slope v), hv, mul_div_cancel₀ _ a.w_pos.ne']
      ring
    rw [hpsi]
    exact mul_nonneg a.w_pos.le h
  linarith only [hh, a.loss hv, a.majorant hv, mul_pos (slope_pos v) a.τ_pos]

theorem Step.transfers (a : Step m M n R R' w w' p L κ τ z x x')
    {b : ℝ} (hb : 0 ≤ b) (h : b < x - psi R w p) :
    b < x' - psi R' w' p := by
  apply (mul_lt_mul_iff_right₀ a.n_pos).mp
  linarith only [a.improves, hb, h, mul_lt_mul_of_pos_left h a.n_pos]

/-- One oriented rank profile, in units of one fiber. -/
structure Profile where
  rate : ℝ
  width : ℝ
  fibers : ℝ
  red : ℝ → ℝ

def Profile.dual (A : Profile) : Profile :=
  ⟨1 - A.rate, A.width, A.fibers, fun p => A.red (1-p) + p - (1-A.rate)⟩

def Profile.orient (A : Profile) (rev : Bool) : Profile :=
  if rev then A.dual else A

def Profile.gap (A : Profile) (p : ℝ) : ℝ :=
  A.red p - psi A.rate A.width p

def Violation (A : Profile) (b : ℝ) : Prop :=
  ∃ p ∈ Set.Icc (0 : ℝ) 1, b < A.gap p

theorem dual_gap (A : Profile) (hw : 0 < A.width) (p : ℝ) :
    A.dual.gap (1-p) = A.gap p := by
  unfold Profile.gap Profile.dual
  dsimp
  rw [psi_flip hw, sub_sub_cancel]
  ring

theorem unorient {A : Profile} {rev : Bool} (hw : 0 < (A.orient rev).width)
    {b : ℝ} (h : Violation (A.orient rev) b) : Violation A b := by
  cases rev
  · exact h
  · change 0 < A.width at hw
    obtain ⟨q, hq, hv⟩ := h
    change b < A.dual.gap q at hv
    refine ⟨1-q, ⟨by linarith [hq.2], by linarith [hq.1]⟩, ?_⟩
    rw [← dual_gap A hw, sub_sub_cancel]
    exact hv

/-- Sufficient local conditions on a fixed sequence of rank profiles.
The same orientation is used at the two ends of each deletion. -/
def LocalInput (m M κ b : ℝ) (A B : Profile) : Prop :=
  Violation A b → ∃ (rev : Bool) (p : ℝ), p ∈ Set.Icc (0 : ℝ) 1 ∧
    b < (A.orient rev).gap p ∧
    ∃ (L τ z : ℝ), Step m M B.fibers
      (A.orient rev).rate (B.orient rev).rate A.width B.width p
      L κ τ z ((A.orient rev).red p) ((B.orient rev).red p)

theorem propagate {A B : Profile} {b : ℝ} (hb : 0 ≤ b)
    (h : LocalInput m M κ b A B) (ha : Violation A b) : Violation B b := by
  obtain ⟨rev, p, hp, hv, L, τ, z, st⟩ := h ha
  have hw (C : Profile) : (C.orient rev).width = C.width := by
    cases rev <;> rfl
  apply unorient (rev := rev) (by rw [hw]; exact st.w'_pos)
  refine ⟨p, hp, ?_⟩
  unfold Profile.gap at hv ⊢
  rw [hw] at hv ⊢
  exact st.transfers hb hv

/-- Exact amount by which smoothing exceeds the positive part. -/
theorem psi_excess {R w p : ℝ} (hw : 0 < w) :
    psi R w p = max (p-R) 0 + w * soft (-|p-R| / w) := by
  by_cases hp : p-R ≤ 0
  · rw [abs_of_nonpos hp, neg_neg, max_eq_right hp, zero_add]
    rfl
  · have hh := (lt_of_not_ge hp).le
    rw [abs_of_nonneg hh, max_eq_left hh, neg_div, soft_flip]
    unfold psi
    rw [mul_sub w, mul_div_cancel₀ _ hw.ne']
    ring

/-- The two coarse bounds on the last code, far from and near its rate. -/
def TerminalInput (A : Profile) (b : ℝ) : Prop :=
  0 < A.width ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1,
    (A.width < |p - A.rate| → A.red p - max (p-A.rate) 0 ≤ b) ∧
    (|p - A.rate| ≤ A.width →
      A.red p - max (p-A.rate) 0 ≤ A.width * soft (-1))

theorem terminal {A : Profile} {b : ℝ} (hb : 0 ≤ b)
    (ht : TerminalInput A b) : ¬ Violation A b := by
  obtain ⟨hw, h⟩ := ht
  rintro ⟨p, hp, hv⟩
  unfold Profile.gap at hv
  rw [psi_excess hw] at hv
  rcases lt_or_ge A.width |p - A.rate| with hfar | hnear
  · linarith only [hv, (h p hp).1 hfar, mul_pos hw (soft_pos (-|p-A.rate| / A.width))]
  · have he : -1 ≤ -|p - A.rate| / A.width := by
      apply (le_div_iff₀ hw).mpr
      linarith only [hnear]
    have hs : soft (-1) ≤ soft (-|p - A.rate| / A.width) :=
      Real.log_le_log (by positivity) (add_le_add_right (Real.exp_le_exp.mpr he) _)
    linarith only [hv, hb, (h p hp).2 hnear, mul_le_mul_of_nonneg_left hs hw.le]

/-- Comparison along a finite sequence of profiles. No regular sequence
or rank estimate for Reed–Muller codes is assumed to exist implicitly. -/
theorem finite_comparison (A : ℕ → Profile) (h : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (steps : ∀ i < h, LocalInput m M κ b (A i) (A (i+1)))
    (last : TerminalInput (A h) b) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, (A 0).gap p ≤ b := by
  intro p hp
  by_contra! hbad
  have hall (j : ℕ) (hj : j ≤ h) : Violation (A j) b := by
    induction j with
    | zero => exact ⟨p, hp, hbad⟩
    | succ i ih =>
      exact propagate hb (steps i hj) (ih (Nat.le_of_succ_le hj))
  exact terminal hb last (hall h le_rfl)

/-- Conditional square bound, stated for the actual initial profile value. -/
theorem critical (A : ℕ → Profile) (h : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hR : (A 0).rate ∈ Set.Icc (0 : ℝ) 1)
    (hwidth : (A 0).width = b)
    (steps : ∀ i < h, LocalInput m M κ b (A i) (A (i+1)))
    (last : TerminalInput (A h) b) :
    (A 0).red (A 0).rate ≤ (1 + log 2) * b := by
  have hh := finite_comparison A h hb steps last _ hR
  unfold Profile.gap psi soft at hh
  rw [sub_self, zero_div, Real.exp_zero, one_add_one_eq_two, hwidth] at hh
  linarith only [hh]

end RM.Signed

