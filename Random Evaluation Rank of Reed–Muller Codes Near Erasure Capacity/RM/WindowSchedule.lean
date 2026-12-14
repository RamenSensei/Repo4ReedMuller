import RM.Window
import RM.MinorSchedule

/-! The terminal comparison uses the same order increment in both
orientations. The constants below budget a common margin for the
coarse estimate, the final shift and the two tails. -/
namespace RM.History.Contact
open Real Iso
noncomputable section

variable {m r : ℕ} {p : ℝ}

private theorem terminal_scale (hm : 10^24 ≤ m) (hc : centralCut m ≤ balance m r) :
    (10:ℝ)^12 ≤ W m r ∧ W m r ≤ (m:ℝ)/1000 ∧ depth m r ≤ W m r/2800 := by
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  have hl := depth_one (scale_of_central hc)
  have h0 := zero_le_one.trans hl
  have hu := depth_central hc
  refine ⟨le_trans (Real.le_sqrt_of_sq_le ?_) (W_lower (scale_of_central hc)),?_,?_⟩
  · linarith only [hm']
  · refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) m),sq_nonneg (m:ℝ)]
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2800)]
    apply Real.le_sqrt_of_sq_le
    linarith only [mul_le_mul_of_nonneg_right hu h0,sq_nonneg (depth m r)]

theorem window_room (hm : 10^24 ≤ m) (hc : centralCut m ≤ balance m r) (hr : r < m) :
    terminalShift m r ≤ r ∧ r+terminalShift m r < m := by
  have hb := scale_of_central hc
  have hw := (terminal_scale hm hc).2.1
  have ht : (terminalShift m r:ℝ) ≤ 88/1000*W m r := Nat.floor_le (by unfold W; positivity)
  have hz : √((35/100:ℝ)*m*depth m r) ≤ W m r := Real.sqrt_le_sqrt (by
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (depth_bounds hb).1])
  have hs (u : ℕ) (hu : balance m r ≤ rate m u) : terminalShift m r ≤ u := by
    exact_mod_cast (show (terminalShift m r:ℝ) ≤ u by
      linarith only [order_lower hm hb hu,hw,ht,hz,Nat.cast_nonneg (α:=ℝ) m])
  have h₁ := hs r (min_le_left _ _)
  have h₂ := hs (m-1-r) (by rw [dual_rate hr]; exact min_le_right _ _)
  omega

private theorem terminal_polynomial (hm : 10^24 ≤ m) (hc : centralCut m ≤ balance m r) :
    512 * (m:ℝ) ≤ (2:ℝ)^(W m r/5000) := by
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  let z := √(m:ℝ)/40000
  have hz : 0 ≤ z := by unfold z; positivity
  have hu : z ≤ exp z := by linarith only [Real.add_one_le_exp z]
  have hv : 512 * (m:ℝ) ≤ z^4 := by
    unfold z
    rw [div_pow,show (√(m:ℝ))^4 = (m:ℝ)^2 by
      rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]]
    linarith only [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α:=ℝ) m),hm']
  apply le_trans (hv.trans (pow_le_pow_left₀ hz hu 4))
  rw [← exp_nat_mul,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_le_exp]
  unfold z
  push_cast
  linarith only [mul_le_mul_of_nonneg_right log_two_gt_d9.le
    (show 0 ≤ W m r by unfold W; positivity),W_lower (scale_of_central hc),
    Real.sqrt_nonneg (m:ℝ)]

private theorem terminal_shift_bound (hm : 10^24 ≤ m) (hc : centralCut m ≤ balance m r) :
    discardShift m (terminalShift m r) ≤
      (2:ℝ)^(-(8/10000)*W m r) * (2:ℝ)^(-(43/1000)*W m r) / 2 := by
  have hh : 88/1000 * W m r < (terminalShift m r:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [shift_eq,le_div_iff₀ (by norm_num),mul_right_comm,
    show 128*(m:ℝ)*2 = 512*(m:ℝ)/2 by ring]
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (terminal_polynomial hm hc) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity))
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2) (-(8/10000)*W m r),
    div_mul_eq_mul_div,div_le_iff₀ (by norm_num),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    show (2:ℝ)^(-(8/10000)*W m r + -(43/1000)*W m r)*2 =
      (2:ℝ)^(-(8/10000)*W m r + -(43/1000)*W m r + 1) by
        conv_rhs => rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [hh]

private theorem terminal_tail (hm : 10^24 ≤ m) :
    Coarse.tail m ≤ (2:ℝ)^(-3*(m:ℝ)) := by
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  rw [Coarse.tail,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α:=ℝ) m), hm']

private theorem terminal_soft : (1:ℝ)/8 ≤ Signed.soft (-1) := by
  have hh : 1/4 ≤ exp (-(1:ℝ)) := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (exp_pos _) (by linarith only [exp_one_lt_d9])
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<1+1/4)
  norm_num at h
  exact le_trans (by linarith only [h] : (1:ℝ)/8 ≤ log (1+1/4))
    (log_le_log (by norm_num) (by linarith only [hh]))

private theorem terminal_margin (hm : 10^24 ≤ m) (hc : centralCut m ≤ balance m r)
    (ha : (999999/1000000:ℝ)*balance m r ≤ min p (1-p))
    (ha' : min p (1-p) ≤ (1000001/1000000:ℝ)*balance m r) :
    2 * (2:ℝ)^(-(8/10000)*W m r) ≤ (min p (1-p))^2/100 := by
  obtain ⟨hp,_,hh⟩ := log_window hc ha ha'
  obtain ⟨hw,_,hl⟩ := terminal_scale hm hc
  rw [le_div_iff₀ (by norm_num),mul_right_comm,
    ← exp_log (by norm_num : (0:ℝ)<2*100),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    ← exp_add,← exp_log (pow_pos hp 2),exp_le_exp,log_pow]
  push_cast
  have hh1 : log (2*100) ≤ 199 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2*100)]
  have hh2 : 69/100 * W m r ≤ log 2 * W m r := mul_le_mul_of_nonneg_right
    (by linarith only [log_two_gt_d9]) (by unfold W; positivity)
  rw [mul_left_comm (log 2) (-(8/10000)) (W m r)]
  apply le_trans (add_le_add hh1 (mul_le_mul_of_nonpos_left hh2 (by norm_num)))
  linarith only [hh,hl,hw]

private theorem terminal_at_center (hm : 10^24 ≤ m) (hc : centralCut m ≤ balance m r) :
    (2:ℝ)^(-(43/1000)*W m r) ≤ (2:ℝ)^(-(42/1000)*W m r) * Signed.soft (-1) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left terminal_soft (by positivity))
  rw [show (1:ℝ)/8 = 2^(-(3:ℝ)) by norm_num,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [(terminal_scale hm hc).1]

private theorem terminal_slope (hm : 10^24 ≤ m) (hc : centralCut m ≤ balance m r) :
    2 * (2:ℝ)^(-(43/1000)*W m r) ≤
      (2:ℝ)^(-(8/10000)*W m r) * (2:ℝ)^(-(42/1000)*W m r) := by
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),
    show 2 * (2:ℝ)^(-(43/1000)*W m r) = (2:ℝ)^(1 + -(43/1000)*W m r)
      by rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [(terminal_scale hm hc).1]

theorem window_schedule (hm : 10^24 ≤ m) (hc : centralCut m ≤ balance m r)
    (ha : (999999/1000000:ℝ)*balance m r ≤ min p (1-p))
    (ha' : min p (1-p) ≤ (1000001/1000000:ℝ)*balance m r) :
    ∃ β w e : ℝ, Coarse.Schedule m (terminalShift m r) p β w e (RM.width m r) ∧
      w=(2:ℝ)^(-(42/1000)*W m r) ∧ e ≤ w * Signed.soft (-1) ∧
      2*β ≤ (min p (1-p))^2/100 := by
  let β := (2:ℝ)^(-(8/10000)*W m r)
  let w := (2:ℝ)^(-(42/1000)*W m r)
  let e := (2:ℝ)^(-(43/1000)*W m r)
  have hβ : 0 < β := by unfold β; positivity
  have hw : 0 < w := by unfold w; positivity
  have he : 0 < e := by unfold e; positivity
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  obtain ⟨hl,hu,_⟩ := terminal_scale hm hc
  have hb := scale_of_central hc
  have ha0 := (log_window hc ha ha').1
  obtain ⟨hp,hp'⟩ := lt_min_iff.mp ha0
  have hmarg : 2*β ≤ (min p (1-p))^2/100 := terminal_margin hm hc ha ha'
  have hcap : β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by linarith only [hl])
  have hwβ : w ≤ β := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hl])
  have hfit : w ≤ min p (1-p) := by
    have hh := min_le_left p (1-p)
    have hc' : min p (1-p) ≤ 1 := by linarith only [hh,hp']
    linarith only [hwβ,hmarg,ha0,mul_le_mul_of_nonneg_left hc' ha0.le]
  have hlog : Real.log (1/β) ≤ m := by
    rw [one_div,log_inv]
    unfold β
    rw [Real.log_rpow (by norm_num)]
    linarith only [hu,hm',mul_le_mul_of_nonneg_right log_two_lt_d9.le
      (show 0 ≤ W m r by unfold W; positivity)]
  have hs : 2*e ≤ β*w := terminal_slope hm hc
  have hΔ : discardShift m (terminalShift m r) ≤ β*e/2 := terminal_shift_bound hm hc
  have hstep : discardShift m (terminalShift m r) ≤ w/2 := by
    linarith only [hΔ,hs,mul_le_mul_of_nonneg_right hcap he.le,
      mul_le_mul_of_nonneg_right hcap hw.le, hw]
  have htail : Coarse.tail m ≤ β*e/2 := by
    rw [le_div_iff₀ (by norm_num)]
    apply le_trans (mul_le_mul_of_nonneg_right (terminal_tail hm) (by norm_num))
    unfold β e
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),
      show (2:ℝ)^(-3*(m:ℝ))*2 = (2:ℝ)^(-3*(m:ℝ)+1) by
        rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hu,hm']
  have hout : Coarse.tail m ≤ β*RM.width m r := by
    apply (terminal_tail hm).trans
    unfold β RM.width
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hu,hm',(depth_bounds hb).1, labels_central hc]
  exact ⟨β,w,e,⟨hp,sub_pos.mp hp',hβ,hw,he,RM.width_pos m r,hlog,
    by linarith only [(le_min_iff.mp hfit).2],by linarith only [(le_min_iff.mp hfit).1],
    hstep,by linarith only [htail,hΔ],hout,hs⟩,rfl,terminal_at_center hm hc,hmarg⟩

end
end RM.History.Contact

