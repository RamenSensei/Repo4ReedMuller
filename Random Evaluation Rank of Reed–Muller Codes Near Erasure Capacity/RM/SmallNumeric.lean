import RM.SmallPower

/-! Explicit bounds on the generating function of the two sections. -/
namespace RM.Small
open Real
noncomputable section

theorem exponent_bounds (s : ℝ) :
    s/2 ≤ (exponent s - 1)*log 2 ∧
    (exponent s - 1)*log 2 ≤ s/2 + s^2/8 := by
  have hh : exp (s/2) * cosh (s/2) = (1+exp s)/2 := by
    rw [cosh_eq,mul_div_assoc',mul_add,← exp_add,← exp_add,
      add_neg_cancel,exp_zero,add_halves]
    ring
  have h₀ : 1 ≤ cosh (s/2) := by
    rw [cosh_eq]
    linarith only [add_one_le_exp (s/2),add_one_le_exp (-(s/2))]
  have he : (exponent s - 1)*log 2 = s/2 + log (cosh (s/2)) := by
    rw [exponent,sub_mul,one_mul,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne',
      ← log_div (by positivity) (by norm_num),← hh, log_mul (exp_pos _).ne' (cosh_pos _).ne',log_exp]
  have hu := log_le_log (cosh_pos _) (cosh_le_exp_half_sq (s/2))
  rw [log_exp] at hu
  rw [he]
  constructor <;> linarith only [log_nonneg h₀,hu]

private theorem tilted_log {s b j A d : ℝ}
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hA : 10^10 ≤ A) (hj : j ≤ b/2 + 8/100*A)
    (hd : log d ≤ (b - 85/100*A + 2)*log 2) :
    s*(j-b)+(exponent s-1)*log d ≤
      s* (8/100*A) + b*s^2/8 - s/2 * (85/100*A-2) := by
  obtain ⟨hl,hu⟩ := exponent_bounds s
  have h₁ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr (exp_ge_one hs))
  have h₂ := mul_le_mul_of_nonneg_left hj hs
  have h₃ := mul_le_mul_of_nonneg_right hl (show 0 ≤ 85/100*A-2 by linarith only [hA])
  have h₄ := mul_le_mul_of_nonneg_left hu hb
  linarith only [h₁,h₂,h₃,h₄]

theorem power_bound {b j A d : ℝ} (hb : 0 < b) (hA : 10^10 ≤ A)
    (hj : j ≤ b/2 + 8/100*A) (hd : log d ≤ (b - 85/100*A + 2)*log 2) (hd' : 0 < d)
    {s : ℝ} (hs : s = 136/100*A/b) :
    exp (s*(j-b)) * d ^ exponent s ≤ exp (-(23/100)*A^2/b) * d := by
  have ha : 0 < A := by linarith only [hA]
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hh := tilted_log hs0 hb.le hA hj hd
  have he : s* (8/100*A) + b*s^2/8 - s/2 * (85/100*A-2) ≤ -(23/100)*A^2/b := by
    rw [hs]
    field_simp
    linarith only [hA]
  rw [Real.rpow_def_of_pos hd',← exp_add]
  conv_rhs => rhs; rw [← exp_log hd']
  rw [← exp_add,exp_le_exp]
  linarith only [hh,he]

end
end RM.Small

