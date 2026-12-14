import RM.ContactHorizon

/-! The cumulative loss dominates the negative width increments. The
estimate holds on every deletion plan, including prefixes that may fail
the low-weight support condition. -/
namespace RM.History
open Finset Real
noncomputable section

namespace Contact
variable {m r i : ℕ}

theorem size_slack (hm : 10^24 ≤ m) :
    (2:ℝ)^(256:ℝ) * m ≤ (2:ℝ)^(√(m:ℝ)/10000) := by
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  let t := √(m:ℝ)/200000
  have ht : 0 ≤ t := by unfold t; positivity
  have h₁ : t ≤ Real.exp t := by linarith only [Real.add_one_le_exp t]
  have h₂ : (m:ℝ) ≤ t^4 := by
    unfold t
    rw [div_pow,show (√(m:ℝ))^4 = (m:ℝ)^2 by
      rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]]
    linarith only [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α:=ℝ) m),hm']
  have h₃ : (m:ℝ) ≤ (2:ℝ)^(√(m:ℝ)/20000) := by
    apply le_trans (h₂.trans (pow_le_pow_left₀ ht h₁ 4))
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
    unfold t
    push_cast
    linarith only [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (Real.sqrt_nonneg (m:ℝ)),
      Real.sqrt_nonneg (m:ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (2:ℝ)^(256:ℝ)))
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hs : (10:ℝ)^12 ≤ √(m:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [hm'])
  linarith only [hs]

theorem tau_eq (m r i : ℕ) :
    τ m r i = (2:ℝ)^(-3*depth m r - 400*δ m r*D m r (i+1)) := by
  simp only [τ,δ,D,Nat.cast_succ]

theorem tau_mono {j : ℕ} (h : i ≤ j) :
    τ m r i ≤ τ m r j := by
  rw [tau_eq,tau_eq]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (D_anti (Nat.succ_pos i) (Nat.succ_le_succ h)) (by unfold δ; positivity)) _

theorem kappa_eq (hb : scale m ≤ balance m r) :
    κ m r = (2:ℝ)^(-depth m r - 16) := by
  rw [κ,balance_rpow hb,Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  norm_num

theorem absorb (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r)
    (hi : i+1 ≤ horizon m r) :
    8 * τ m r i ≤ κ m r * floorRate m (labelBits m r) (depth m r) (D m r (i+1)) /
      (400*m) := by
  have hd := (δ_bounds hm hb).1
  have he := (A_lower hm hb).trans (D_lower m r (i+1) (Nat.succ_pos i) hi)
  have hf := mul_le_mul hd he (by positivity) (show 0 ≤ δ m r by unfold δ; positivity)
  have hk : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [le_div_iff₀ (by positivity),kappa_eq hb, floorRate,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  have hc : 8 * τ m r i * (400*m) ≤ τ m r i * (2:ℝ)^(√(m:ℝ)/10000) := by
    rw [show 8 * τ m r i * (400*m) = τ m r i * (3200*m) by ring]
    apply mul_le_mul_of_nonneg_left _ (by unfold τ; positivity)
    apply le_trans _ (size_slack hm)
    exact mul_le_mul_of_nonneg_right (by norm_num) hk.le
  apply hc.trans
  rw [tau_eq,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hs : (10:ℝ)^12 ≤ √(m:ℝ) := Real.le_sqrt_of_sq_le (by
    linarith only [show (10:ℝ)^24 ≤ m by exact_mod_cast hm])
  unfold δ at *
  linarith only [hf,hs,depth_one hb]

theorem horizon_range (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r)
    (hi : 0 < i) (hh : i ≤ horizon m r) :
    1 ≤ D m r i ∧ D m r i ≤ labelBits m r :=
  ⟨le_trans (by linarith only [A_large hm hb]) (D_lower m r i hi hh),D_upper m r i hi⟩

end Contact

open Contact

namespace Plan
variable {m r : ℕ}

theorem nullity_bound (a : Plan m r) (i : ℕ) (hi : 0 < i) (hh : i ≤ a.h)
    (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    (i:ℝ)/2 ≤ a.totalNullity (cutoff (labelBits m r) (D m r i)) i := by
  let j := cutoff (labelBits m r) (D m r i)
  have hc := a.total_lower i j hh
  have hc' : (i:ℝ) + 2 * K (labelBits m r) j ≤
      a.totalNullity j i + 2 * (N (labelBits m r):ℝ) := by exact_mod_cast hc
  have hx := (horizon_range hm hb hi (hh.trans_eq a.h_eq)).1
  have hpos : 0 < (labelBits m r:ℝ) :=
    zero_lt_one.trans_le (hx.trans (D_upper m r i hi))
  have hu := cutoff_tail hpos hx
  change 1 - rate (labelBits m r) j ≤ _ at hu
  rw [D_pow m r i hi,M_eq] at hu
  have hz := mul_le_mul_of_nonneg_left hu (N_pos_cast (labelBits m r)).le
  rw [mul_sub,mul_one,N_mul_rate, ← mul_div_assoc,mul_div_cancel₀ _ (N_pos_cast _).ne'] at hz
  change (i:ℝ)/2 ≤ a.totalNullity j i
  linarith only [hc',hz,Nat.cast_nonneg (α:=ℝ) i]

theorem accumulated (a : Plan m r) (i : ℕ) (hi : 0 < i) (hh : i ≤ a.h)
    (hm : 10^24 ≤ m) (hr : r < m) (hb : scale m ≤ balance m r) :
    (i:ℝ)/2 * floorRate m (labelBits m r) (depth m r) (D m r i) ≤
      ∑ k ∈ range i, a.loss k := by
  have hx := horizon_range hm hb hi (hh.trans_eq a.h_eq)
  have h₀ := free_rate hm hb (show balance m r ≤ rate m r from min_le_left _ _) hx.1 hx.2
  have h₁ := free_rate hm hb (show balance m r ≤ rate m (m-1-r) by
    rw [dual_rate hr]; exact min_le_right _ _) hx.1 hx.2
  have hp : 0 ≤ floorRate m (labelBits m r) (depth m r) (D m r i) := by
    unfold floorRate
    positivity
  exact (mul_le_mul_of_nonneg_right (a.nullity_bound i hi hh hm hb) hp).trans
    (a.loss_sum hr _ hp h₀ h₁ i hh)


theorem width_accumulated (a : Plan m r) (i : ℕ) (hi : 0 < i) (hh : i ≤ a.h)
    (hm : 10^24 ≤ m) (hr : r < m) (hb : scale m ≤ balance m r) :
    width m r + (i:ℝ) / M m r * (κ m r *
      floorRate m (labelBits m r) (depth m r) (D m r i) / (400*m)) ≤
      (a.state i).width := by
  let L := floorRate m (labelBits m r) (depth m r) (D m r i)
  let c := κ m r * L / (400*m)
  have hc : ∑ k ∈ range i, 8 * τ m r k ≤ i*c := by
    have hu : ∀ k ∈ range i, 8 * τ m r k ≤ c := by
      intro k hk
      have hk' := mem_range.mp hk
      have hv : 8 * τ m r (i-1) ≤ c := by
        have h := absorb hm hb (i:=i-1) (by rwa [Nat.sub_add_cancel hi,← a.h_eq])
        rw [Nat.sub_add_cancel hi] at h
        exact h
      exact (mul_le_mul_of_nonneg_left (tau_mono (Nat.le_sub_one_of_lt hk'))
        (by norm_num)).trans hv
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hu
  have hp : 0 < κ m r := by rw [kappa_eq hb]; positivity
  have hu : 2 * i * c ≤ ∑ k ∈ range i, κ m r * a.loss k / (100*m) := by
    conv_rhs => simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
    rw [← div_eq_mul_inv]
    apply le_trans _ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (a.accumulated i hi hh hm hr hb) hp.le) (by positivity))
    unfold c L
    exact le_of_eq (by ring)
  change width m r + (i:ℝ)/M m r * c ≤ width m r + _
  rw [sum_sub_distrib,div_mul_eq_mul_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hu,hc])
    (M_pos m r).le)

theorem width_floor (a : Plan m r) (i : ℕ) (hh : i ≤ a.h)
    (hm : 10^24 ≤ m) (hr : r < m) (hb : scale m ≤ balance m r) :
    width m r ≤ (a.state i).width := by
  rcases Nat.eq_zero_or_pos i with he|hi
  · rw [he,a.start]
  · apply le_trans _ (a.width_accumulated i hi hh hm hr hb)
    apply le_add_of_nonneg_right
    rw [kappa_eq hb]
    have hp := M_pos m r
    unfold floorRate
    positivity

theorem width_pos (a : Plan m r) (i : ℕ) (hh : i ≤ a.h)
    (hm : 10^24 ≤ m) (hr : r < m) (hb : scale m ≤ balance m r) :
    0 < (a.state i).width :=
  (RM.width_pos m r).trans_le (a.width_floor i hh hm hr hb)

end Plan
end
end RM.History
