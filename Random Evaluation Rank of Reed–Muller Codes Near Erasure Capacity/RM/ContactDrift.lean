import RM.ContactTerminal

/-! Uniform drift bounds for every prefix. These also give the density and
quadratic tolerance in the local comparison for any violating maximizer. -/
namespace RM.History
open Finset Signed Real
noncomputable section

namespace Contact
variable {m r : ℕ}

theorem label_lower (m r : ℕ) :
    28/1000000*m + 5 * depth m r - 2 ≤ labelBits m r := by
  unfold labelBits
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [Nat.lt_floor_add_one (((28/1000000:ℝ)*m + 5 * depth m r) / 2)]

theorem square_lower (hm : 10^24 ≤ m) : (10:ℝ)^12 ≤ √(m:ℝ) :=
  Real.le_sqrt_of_sq_le (by linarith only [show (10:ℝ)^24 ≤ m by exact_mod_cast hm])

theorem square_scale (hm : 10^24 ≤ m) : (10:ℝ)^12 * √(m:ℝ) ≤ m := by
  have hh := mul_le_mul_of_nonneg_right (square_lower hm) (Real.sqrt_nonneg (m:ℝ))
  rwa [← sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hh

theorem depth_W (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    depth m r ≤ 459/100000 * W m r := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply le_of_mul_le_mul_left _ hp
  have hh := mul_le_mul_of_nonneg_left (W_upper hb) (show 0 ≤ W m r by unfold W; positivity)
  linarith only [hh,W_sq hb]

theorem A_slack (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    depth m r + √(m:ℝ)/10000 ≤ A m r := by
  apply le_min
  · linarith only [W_lower hb,depth_W hm hb,Real.sqrt_nonneg (m:ℝ)]
  · linarith only [square_scale hm,square_lower hm,(depth_bounds hb).2,
      (label_bounds (by omega) hb).1]

theorem initial_slack (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    depth m r + √(m:ℝ)/10000 ≤ 92/100*labelBits m r - 3*depth m r := by
  linarith only [square_scale hm,square_lower hm,depth_one hb,label_lower m r]

theorem small_power (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r)
    {z : ℝ} (hz : depth m r + √(m:ℝ)/10000 ≤ z) :
    m * (2:ℝ)^(-z) ≤ balance m r / 100000000 := by
  have hh : (100000000:ℝ)*m ≤ (2:ℝ)^(√(m:ℝ)/10000) := by
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (size_slack hm)
  rw [le_div_iff₀ (by norm_num),balance_rpow hb,
    show (m:ℝ)* (2:ℝ)^(-z)*100000000 = 100000000*m * (2:ℝ)^(-z) by ring]
  apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hz])

theorem fraction {i : ℕ} (hi : i ≤ horizon m r) :
    (i:ℝ) / M m r ≤ (2:ℝ)^(-A m r) := by
  have hh : (i:ℝ) ≤ M m r * (2:ℝ)^(-A m r) := (Nat.cast_le.mpr hi).trans
    (Nat.floor_le (mul_nonneg (M_pos _ _).le (by positivity)))
  rwa [div_le_iff₀ (M_pos _ _),mul_comm]

theorem tau_sq {i : ℕ} (hi : i < horizon m r)
    (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    (τ m r i)^2 ≤ balance m r/100000 := by
  have hd := (δ_bounds hm hb).1
  have he := (A_lower hm hb).trans (D_lower m r (i+1) (Nat.succ_pos i) hi)
  have hf := mul_le_mul hd he (by positivity) (show 0 ≤ δ m r by unfold δ; positivity)
  have hl : depth m r + √(m:ℝ)/10000 ≤ 3*depth m r + 400*δ m r*D m r (i+1) := by
    linarith only [hf,depth_one hb,Real.sqrt_nonneg (m:ℝ)]
  have hs := small_power hm hb hl
  rw [neg_add,← sub_eq_add_neg,← neg_mul,← tau_eq] at hs
  have hp : 0 < τ m r i := by unfold τ; positivity
  have hh : τ m r i ≤ m := by
    have hu : τ m r i ≤ 1 := by
      rw [tau_eq]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      linarith only [hf,depth_one hb,Real.sqrt_nonneg (m:ℝ)]
    exact hu.trans (by exact_mod_cast (show 1 ≤ m by omega))
  have ha : 0 < balance m r := (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le hb
  linarith only [hs,mul_le_mul_of_nonneg_right hh hp.le,ha]

end Contact

open Contact

namespace Plan
variable {m r : ℕ} {a : Plan m r} {i : ℕ} {p : ℝ}

theorem loss_le_one (a : Plan m r) (i : ℕ) (hi : i < a.h) (hr : r < m) :
    a.loss i ≤ 1 := by
  obtain ⟨t,ht⟩ := a.firstOrder_exists i hi
  rw [a.supported i hi hr ht]
  exact Overlap.rate_le_one _ _

theorem rate_increment (a : Plan m r) (i : ℕ) (hi : i < a.h) (hr : r < m) :
    let v := (a.state i).fibers * (a.state i).rate -
      (a.state (i+1)).fibers * (a.state (i+1)).rate
    0 ≤ v ∧ v ≤ 1 := by
  have he : a.loss i =
      (a.state i).fibers * (a.now i).rate - (a.state (i+1)).fibers * (a.after i).rate := by
    unfold Plan.loss Plan.now Plan.after
    cases a.rev i <;> rfl
  have hp := a.loss_nonneg i hi
  have hu := a.loss_le_one i hi hr
  rw [he] at hp hu
  unfold Plan.now Plan.after at hp hu
  cases hre : a.rev i
  · rw [hre] at hp hu
    exact ⟨hp,hu⟩
  · simp only [hre,Profile.orient,if_true,Profile.dual,a.count,Nat.cast_succ] at hp hu ⊢
    constructor <;> linarith only [hp,hu]

theorem rate_sum (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) (hr : r < m) :
    let v := M m r * rate m r - (a.state i).fibers * (a.state i).rate
    0 ≤ v ∧ v ≤ i := by
  induction i with
  | zero => simp [a.start,initial]
  | succ i ih =>
    obtain ⟨h₀,h₁⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨h₂,h₃⟩ := a.rate_increment i hi hr
    simp only [Nat.cast_succ]
    constructor <;> linarith only [h₀,h₁,h₂,h₃]

theorem drift (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) (hr : r < m) :
    |(a.now i).rate - a.startRate i| ≤ 2 * (2:ℝ)^(-A m r) := by
  have he : |(a.now i).rate - a.startRate i| = |(a.state i).rate - rate m r| := by
    unfold Plan.now Plan.startRate
    cases a.rev i
    · rfl
    · change |1-(a.state i).rate - (1-rate m r)| = _
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
  have hp : (0:ℝ) < (a.state i).fibers := by
    rw [a.count]
    linarith only [M_pos m r,a.h_bound,show (i:ℝ) ≤ a.h by exact_mod_cast hi]
  have hh : M m r / 2 ≤ (a.state i).fibers := by
    rw [a.count]
    linarith only [a.h_bound,show (i:ℝ) ≤ a.h by exact_mod_cast hi]
  have hr' := rate_mem m r
  obtain ⟨h₀,h₁⟩ := a.rate_sum i hi hr
  have hl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hr'.1
  have hu := mul_le_mul_of_nonneg_left hr'.2 (Nat.cast_nonneg (α:=ℝ) i)
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (fraction (hi.trans_eq a.h_eq)) (by norm_num))
  rw [← mul_div_assoc,show (2:ℝ)*i/M m r = i/(M m r/2) by ring]
  apply le_trans _ (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos (M_pos _ _)) hh)
  rw [le_div_iff₀ hp, ← abs_of_pos hp,← abs_mul,abs_le]
  simp only [a.count] at h₀ h₁ ⊢
  constructor <;> linarith only [h₀,h₁,hl,hu,Nat.cast_nonneg (α:=ℝ) i]


theorem width_upper (a : Plan m r) (i : ℕ) (hi : i ≤ a.h)
    (hm : 10^24 ≤ m) (hr : r < m) (hb : scale m ≤ balance m r) :
    (a.state i).width ≤ width m r + (2:ℝ)^(-A m r) := by
  have hp : 0 < κ m r := by rw [kappa_eq hb]; positivity
  have hk : κ m r ≤ 1 := by
    have hh : balance m r ≤ 1 := (min_le_left _ _).trans (rate_mem m r).2
    unfold κ
    linarith only [hh]
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  have hu : ∀ j ∈ range i, κ m r * a.loss j / (100*m) - 8 * τ m r j ≤ 1 := by
    intro j hj
    have ht : 0 < τ m r j := by unfold τ; positivity
    apply le_trans (sub_le_self _ (by positivity))
    rw [div_le_iff₀ (by linarith only [hm'])]
    linarith only [mul_le_mul_of_nonneg_left (a.loss_le_one j ((mem_range.mp hj).trans_le hi) hr)
      hp.le,hk,hm']
  have hh := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul,card_range,mul_one] at hh
  exact add_le_add le_rfl ((div_le_div_of_nonneg_right hh (M_pos _ _).le).trans
    (fraction (hi.trans_eq a.h_eq)))

theorem Tangency.near (h : a.Tangency i p) (hi : i ≤ a.h)
    (hm : 10^24 ≤ m) (hr : r < m) (hb : scale m ≤ balance m r) :
    |p-a.startRate i| ≤ balance m r / 2000000 := by
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  have hw := a.width_pos i hi hm hr hb
  have h₀ := h.contact.1
  have h₁ := h.contact.2
  rw [Plan.logOdds,le_div_iff₀ hw] at h₀
  rw [Plan.logOdds,div_le_iff₀ hw] at h₁
  have hx : |p - (a.now i).rate| ≤ m * (a.state i).width := by
    rw [abs_le]
    constructor <;> linarith only [h₀,h₁,mul_pos
      (show 0 < (m:ℝ) by linarith only [hm']) hw]
  have hl := small_power hm hb (initial_slack hm hb)
  change m * width m r ≤ _ at hl
  have hh := small_power hm hb (A_slack hm hb)
  have hc := mul_le_mul_of_nonneg_left (a.width_upper i hi hm hr hb)
    (Nat.cast_nonneg (α:=ℝ) m)
  have ht := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ m by linarith only [hm'])
    (show 0 ≤ (2:ℝ)^(-A m r) by positivity)
  have hbal := (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le hb
  refine (abs_sub_le p (a.now i).rate (a.startRate i)).trans ?_
  linarith only [a.drift i hi hr,hx,hl,hh,hc,ht,hbal]

end Plan
end
end RM.History
