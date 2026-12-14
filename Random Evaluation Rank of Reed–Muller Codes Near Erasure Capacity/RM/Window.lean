import RM.Small
import RM.WindowRate

/-! The two order shifts for terminal states in the central band. -/
namespace RM.History.Contact
open Real
noncomputable section

def terminalShift (m r : ℕ) := ⌊88/1000*W m r⌋₊

variable {m r d : ℕ} {p a : ℝ}

theorem log_window (hc : centralCut m ≤ balance m r)
    (ha : (999999/1000000:ℝ)*balance m r ≤ a)
    (ha' : a ≤ (1000001/1000000:ℝ)*balance m r) :
    0 < a ∧ 69/100 * depth m r ≤ -log a ∧ -log a ≤ 7/10 * depth m r := by
  have hb : 0 < balance m r :=
    (show 0 < centralCut m from Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le hc
  have ha0 : 0 < a := (show 0 < 999999/1000000 * balance m r by positivity).trans_le ha
  have h₀ := log_le_log (by positivity) ha
  have h₁ := log_le_log ha0 ha'
  have hl := depth_one (scale_of_central hc)
  have he : log (balance m r) = -(depth m r * log 2) := by
    rw [depth,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',neg_neg]
  rw [log_mul (by norm_num) hb.ne',he] at h₀ h₁
  refine ⟨ha0,?_,?_⟩
  · linarith only [h₁,hl,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (zero_le_one.trans hl),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000001/1000000)]
  · have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<999999/1000000)
    norm_num at hh
    linarith only [h₀,hl,
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (zero_le_one.trans hl),hh]

theorem depth_width (hc : centralCut m ≤ balance m r) :
    depth m r ≤ W m r / 1000 := by
  have hl := depth_one (scale_of_central hc)
  have h0 := zero_le_one.trans hl
  have hu := depth_central hc
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000)]
  apply Real.le_sqrt_of_sq_le
  linarith only [mul_le_mul_of_nonneg_right hu h0,sq_nonneg (depth m r)]

theorem window_tilt (hm : 10^24 ≤ m) (hd : (999/1000:ℝ)*m ≤ d) (_hd' : d ≤ m)
    (hc : centralCut m ≤ balance m r)
    (ha : (999999/1000000:ℝ)*balance m r ≤ a)
    (ha' : a ≤ (1000001/1000000:ℝ)*balance m r)
    (hh : a ≤ 1/2) : ∃ q, RM.Window.Tilt d a (terminalShift m r) q := by
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  obtain ⟨ha0,hl,hu⟩ := log_window hc ha ha'
  have hb := scale_of_central hc
  have hdepth := depth_one hb
  have hd0 : 0 < (d:ℝ) := by linarith only [hm',hd]
  have h0 : 0 < 1-a := by linarith only [hh]
  let q := √(a/(1-a))
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos ha0 h0)
  have he : q^2*(1-a) = a := by
    unfold q
    rw [Real.sq_sqrt (div_nonneg ha0.le h0.le),div_mul_cancel₀ _ h0.ne']
  refine ⟨q,hd0,ha0,hh,hq,he,?_,?_⟩
  · have hs : (terminalShift m r:ℝ) ≤ 88/1000 * W m r :=
      Nat.floor_le (by unfold W; positivity)
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (terminalShift m r)) hs 2
    rw [mul_pow,W,Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hdepth))] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hl hd0.le,
      mul_le_mul_of_nonneg_left hd (zero_le_one.trans hdepth),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (zero_le_one.trans hdepth)]
  · have hv : 88/1000 * W m r < (terminalShift m r:ℝ) + 1 := Nat.lt_floor_add_one _
    have hs : (10:ℝ)^12 ≤ √(m:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [hm'])
    linarith only [hv,hu,depth_width hc,hs,W_lower hb]

theorem window_pair (hm : 10^24 ≤ m) (hd : (999/1000:ℝ)*m ≤ d) (hd' : d ≤ m)
    (hc : centralCut m ≤ balance m r)
    (ha : (999999/1000000:ℝ)*balance m r ≤ min p (1-p))
    (ha' : min p (1-p) ≤ (1000001/1000000:ℝ)*balance m r) (j : ℤ) :
    p*(1-Overlap.rate d (j+terminalShift m r)) +
      (1-p)*Overlap.rate d (j-terminalShift m r) ≥
        p*(1-p)+(min p (1-p))^2/100 := by
  obtain ⟨q,h⟩ := window_tilt hm hd hd' hc ha ha'
    (by linarith only [min_le_left p (1-p),min_le_right p (1-p)])
  exact h.pair j

theorem window_raise (hm : 10^24 ≤ m) (hd : (999/1000:ℝ)*m ≤ d) (hd' : d ≤ m)
    (hc : centralCut m ≤ balance m r)
    (ha : (999999/1000000:ℝ)*balance m r ≤ min p (1-p))
    (ha' : min p (1-p) ≤ (1000001/1000000:ℝ)*balance m r) (j : ℤ) :
    1-Overlap.rate d (j+terminalShift m r) ≥
      (1-Overlap.rate d j)*min p (1-p)/2-(min p (1-p))^2/4 := by
  obtain ⟨q,h⟩ := window_tilt hm hd hd' hc ha ha'
    (by linarith only [min_le_left p (1-p),min_le_right p (1-p)])
  exact h.raise_lower j

end
end RM.History.Contact

