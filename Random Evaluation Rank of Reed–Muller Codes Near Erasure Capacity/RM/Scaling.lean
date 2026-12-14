import RM.IsoTail
import RM.Profile
import RM.Initial
import RM.Budget

/-! Quantifier order and the actual two laws of Theorem 1.
The comparison hypothesis only concerns the middle band and does not
depend on the constant multiplying the sampling gap. -/
namespace RM

theorem threshold : Threshold := Iso.integrated Iso.rootProfile
open Real
noncomputable section

def gapSize (m : ℕ) (c : ℝ) : ℝ := c * (N m:ℝ)^(-(1/50000:ℝ))
def errorBound (m : ℕ) := exp (-((N m:ℝ)^(4973/10000:ℝ)))
def meanBound (m : ℕ) := 9 * (N m:ℝ)^(1 - 21/1000000 : ℝ)

def AtOrder (m r : ℕ) (c : ℝ) : Prop :=
  iid (rate m r) (mean m r) ≤ meanBound m ∧
  fixed (K m r) (mean m r) ≤ meanBound m ∧
  (∀ p : ℝ, rate m r + gapSize m c ≤ p → p ≤ 1 →
    iid p (fail m r) ≤ errorBound m) ∧
  (∀ k : ℕ, K m r + ⌈(N m:ℝ) * gapSize m c⌉₊ ≤ k → k ≤ N m →
    fixed k (fail m r) ≤ errorBound m)

/-- The target proposition, with an explicit uniform constant 9. -/
def UniformScaling : Prop :=
  ∀ c : ℝ, 0 < c → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, AtOrder m r c

def MiddleComparison : Prop :=
  ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, scale m ≤ balance m r → ComparisonInput m r

theorem means {m r : ℕ} (h : Square m r) :
    iid (rate m r) (mean m r) ≤ meanBound m ∧ fixed (K m r) (mean m r) ≤ meanBound m := by
  have hn : (1:ℝ) ≤ N m := by
    rw [show (N m:ℝ)=(2:ℝ)^m by simp [N]]
    exact one_le_pow₀ (by norm_num)
  have he : √(N m:ℝ) ≤ (N m:ℝ) ^ (1 - 21 / 1000000 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  unfold Square at h
  unfold meanBound
  constructor <;> linarith only [h, critical_fixed m r, he, sqrt_nonneg (N m)]

theorem count_slack {m r k : ℕ} {e : ℝ}
    (hk : K m r + ⌈(N m:ℝ) * e⌉₊ ≤ k) :
    (N m:ℝ)*(rate m r + e) ≤ k := by
  rw [mul_add, N_mul_rate]
  have h : (K m r:ℝ) + (⌈(N m:ℝ) * e⌉₊:ℝ) ≤ k := by exact_mod_cast hk
  exact (add_le_add_right (Nat.le_ceil _) _).trans h

theorem feasible_count {m r k : ℕ} {e : ℝ}
    (hk : K m r + ⌈(N m:ℝ) * e⌉₊ ≤ k) (hk' : k ≤ N m) : e ≤ 1 - rate m r := by
  have hh : (k:ℝ) ≤ N m := by exact_mod_cast hk'
  have he : rate m r + e ≤ 1 :=
    le_of_mul_le_mul_left ((count_slack hk).trans (by rwa [mul_one])) (N_pos_cast m)
  linarith

/-- Both sampling laws follow from the same two intermediate thresholds.
This theorem is uniform in the order. The only input at each order is its critical mean. -/
theorem recovery_from_mean (c : ℝ) (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m,
      Square m r → AtOrder m r c := by
  obtain ⟨m₁,h₁⟩ := initial c hc
  obtain ⟨m₂,h₂⟩ := budget c hc
  obtain ⟨m₃,h₃⟩ := Feasible.feasible c hc
  refine ⟨m₁+m₂+m₃,fun m hm r hr hcmp => ?_⟩
  have hn := N_pos_cast m
  have hr0 := (rate_mem m r).1
  let v := gapSize m c / 4
  let p₁ := rate m r + v
  let p₂ := p₁ + v
  let p₃ := p₂ + v
  have hv : 0 < v := by unfold v gapSize; positivity
  have he : gapSize m c = 4*v := by unfold v; ring
  have he3 : p₃ = rate m r + 3*v := by unfold p₃ p₂ p₁; ring
  have hp₁ : 0 ≤ p₁ := add_nonneg hr0 hv.le
  have hp₂ : 0 ≤ p₂ := add_nonneg hp₁ hv.le
  have hp₃ : 0 ≤ p₃ := add_nonneg hp₂ hv.le
  obtain ⟨hmk,hbl,hvar⟩ := h₂ m (by omega)
  have tail : ∀ q : ℝ, p₃ ≤ q → q ≤ 1 → gapSize m c ≤ 1 - rate m r →
      2 * iid q (fail m r) ≤ errorBound m := by
    intro q hq hq' hg
    have hmark := h₁ m (by omega) r hr hcmp hg
    have hdist := (h₃ m (by omega) r hr hg).1
    have hb : iid p₂ (fail m r) ≤ 1/2 :=
      (mark_to_block threshold hp₁ hv.le (by change p₂ ≤ 1; unfold p₃ at hq; linarith) hmark).trans hmk
    have ht := block_tail threshold hp₂ hv.le hq hq' hb
    refine le_trans (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) ?_
    apply le_trans _ hbl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    change -(2:ℝ)^(m-r)*v^2/1600 ≤ -((N m:ℝ)^(49736/100000:ℝ))*v^2/1600
    linarith only [mul_le_mul_of_nonneg_right hdist (sq_nonneg v)]
  obtain ⟨ha,hb⟩ := means hcmp
  refine ⟨ha,hb,?_,?_⟩
  · intro p hp hp'
    have h := tail p (by linarith only [hp,he3,he,hv]) hp' (by linarith only [hp,hp'])
    have hpos : 0 < errorBound m := exp_pos _
    linarith only [h,hpos]
  · intro k hk hk'
    have hg := feasible_count hk hk'
    have hp : p₃ ≤ 1 := by linarith only [he,he3,hg,hv]
    have hs : (N m:ℝ)*v ≤ (k:ℝ)-N m*p₃ := by
      have hh := count_slack hk
      rw [he] at hh
      rw [he3]
      linarith only [hh]
    have hd : (N m:ℝ) * p₃ < k := by linarith only [hs,mul_pos hn hv]
    have hvar' : 2 * ((N m:ℝ)*p₃*(1-p₃)) ≤ ((k:ℝ)-N m*p₃)^2 := by
      apply le_trans _ (pow_le_pow_left₀ (mul_pos hn hv).le hs 2)
      change (N m:ℝ)/2 ≤ ((N m:ℝ)*v)^2 at hvar
      linarith only [hvar, mul_nonneg hn.le (sq_nonneg (p₃-1/2))]
    exact (transfer_event (k:=k) (by rwa [card_point]) hp₃ hp
      (ind_nonneg (bad m r)) (fail_anti m r)
      (by rwa [card_point]) (by rwa [card_point])).trans (tail p₃ le_rfl hp hg)

/-- Unconditional all-order result outside the middle band. -/
theorem exterior (c : ℝ) (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, balance m r ≤ scale m → AtOrder m r c := by
  obtain ⟨u,hu⟩ := recovery_from_mean c hc
  refine ⟨u, fun m hm r hr hbal => hu m hm r hr ?_⟩
  have hh := (critical_trivial m r).trans (mul_le_mul_of_nonneg_left hbal (N_pos_cast m).le)
  rw [scale_mul] at hh
  unfold Square
  have hp := Real.rpow_pos_of_pos (N_pos_cast m) (1 - 21 / 1000000 : ℝ)
  linarith only [hh,hp]

/-- This version uses ComparisonInput throughout the middle band. -/
theorem conditional_scaling (comparison : MiddleComparison) :
    UniformScaling := by
  intro c hc
  obtain ⟨u,hu⟩ := recovery_from_mean c hc
  obtain ⟨w,hw⟩ := comparison
  exact ⟨max u w, fun m hm r hr => hu m ((le_max_left _ _).trans hm) r hr
    (critical_iid m r (hw m ((le_max_right _ _).trans hm) r hr))⟩

end
end RM
