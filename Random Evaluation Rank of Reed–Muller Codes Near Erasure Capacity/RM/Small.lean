import RM.SmallNumeric
import RM.ContactHorizon
import RM.TransitiveExterior

/-! The small-support bound for the label code in the remaining central band. -/
namespace RM.History.Contact
open Real Finset
noncomputable section

variable {m r : ℕ}

theorem scale_of_central (h : centralCut m ≤ balance m r) : scale m ≤ balance m r := by
  have hn : (1:ℝ) ≤ N m := by
    rw [show (N m:ℝ) = (2:ℝ)^m by simp [N]]
    exact one_le_pow₀ (by norm_num)
  exact (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : -(21/1000000:ℝ) ≤ -(1/8000000:ℝ))).trans h

theorem depth_central (h : centralCut m ≤ balance m r) :
    depth m r ≤ (1/8000000:ℝ)*m := by
  have hx := Real.log_le_log (show 0 < centralCut m from Real.rpow_pos_of_pos (N_pos_cast _) _) h
  rw [centralCut,Real.log_rpow (N_pos_cast m),show (N m:ℝ) = (2:ℝ)^m by simp [N],
      Real.log_pow] at hx
  rw [depth,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  linarith only [hx]

theorem labels_central (h : centralCut m ≤ balance m r) :
    (labelBits m r : ℝ) ≤ 28625/1000000000*m := by
  let z := ((28/1000000 : ℝ) * m + 5 * depth m r) / 2
  have lo := (depth_bounds (scale_of_central h)).1
  have hu := Nat.floor_le (show 0 ≤ z by unfold z; positivity)
  unfold z at hu
  rw [labelBits,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hu,depth_central h]

theorem A_sq_central (hm : 10^24 ≤ m) (h : centralCut m ≤ balance m r) :
    53 * depth m r * labelBits m r ≤ A m r ^ 2 := by
  have hb := scale_of_central h
  have hl := (depth_bounds hb).1
  have hh := (label_bounds (by omega) hb).1
  unfold A
  rcases min_choice (39/1000 * W m r) (8/10 * labelBits m r) with hv | hv
  · rw [hv,mul_pow,W,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (labels_central h) hl,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hl]
  · rw [hv]
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (labelBits m r)),
      mul_le_mul_of_nonneg_right (depth_central h) (Nat.cast_nonneg (α:=ℝ) (labelBits m r)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) (labelBits m r))]

private theorem ratio_central (hm : 10^24 ≤ m) (h : centralCut m ≤ balance m r)
    (hb : 0 < (labelBits m r:ℝ)) :
    exp (-(23/100)* A m r ^ 2 / labelBits m r) ≤ balance m r / 20000 := by
  have h₀ : 0 < balance m r := (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le h
  have h₁ := depth_one (scale_of_central h)
  have he : log (balance m r) = -(depth m r * log 2) := by
    rw [depth,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',neg_neg]
  have h₂ : log (20000:ℝ) ≤ 15*log 2 := by
    have hu := log_le_log (by norm_num : (0:ℝ)<20000) (show (20000:ℝ) ≤ 2^15 by norm_num)
    rwa [log_pow,show ((15:ℕ):ℝ)=15 by norm_num] at hu
  have hl : exp (-(23/100)*A m r^2 / labelBits m r) ≤ exp (-(23/100)*53*depth m r) := by
    rw [exp_le_exp,div_le_iff₀ hb]
    linarith only [A_sq_central hm h]
  apply hl.trans
  rw [← exp_log (div_pos h₀ (by norm_num : (0:ℝ)<20000)),log_div h₀.ne' (by norm_num),
    exp_le_exp,he]
  linarith only [h₁,h₂,log_two_lt_d9.le,
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (show 0 ≤ depth m r by linarith only [h₁])]

theorem small (hm : 10^24 ≤ m) (hb : centralCut m ≤ balance m r)
    (D : Finset (Point (labelBits m r)))
    (hD : (D.card:ℝ) ≤ 4 * (2:ℝ)^(-(85/100:ℝ)*A m r) * M m r) :
    (defect ⌊(labelBits m r:ℝ)/2 + 8/100*A m r⌋₊ Dᶜ : ℝ) ≤
      balance m r / 20000 * D.card := by
  rcases Nat.eq_zero_or_pos D.card with h0 | h0
  · rw [card_eq_zero.mp h0,compl_empty,full,Nat.cast_zero,card_empty,Nat.cast_zero,mul_zero]
  have hA := A_large hm (scale_of_central hb)
  have ha : 0 ≤ A m r := by linarith only [hA]
  have hl : 0 < (labelBits m r:ℝ) := by linarith only [A_le m r,hA]
  let s := 136/100 * A m r / labelBits m r
  have hs : 0 ≤ s := by unfold s; positivity
  have hd : 0 < (D.card:ℝ) := by exact_mod_cast h0
  have hh : log D.card ≤ ((labelBits m r : ℝ) - 85/100*A m r + 2)*log 2 := by
    have he := log_le_log hd hD
    rw [log_mul (by positivity) (M_pos _ _).ne',log_mul (by norm_num) (by positivity),
      log_rpow (by norm_num),M,log_pow,show (4:ℝ)=2^2 by norm_num,log_pow] at he
    push_cast at he
    linarith only [he]
  have hj := Nat.floor_le (show 0 ≤ (labelBits m r:ℝ)/2 + 8/100*A m r by positivity)
  apply (Small.dimension_bound hs _ _ D).trans
  exact (Small.power_bound hl hA hj hh hd rfl).trans
    (mul_le_mul_of_nonneg_right (ratio_central hm hb hl) hd.le)

end
end RM.History.Contact

