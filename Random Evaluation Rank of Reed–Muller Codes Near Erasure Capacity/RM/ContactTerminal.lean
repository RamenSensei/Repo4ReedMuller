import RM.ContactInterval

/-! The terminal width at the actual horizon. -/
namespace RM.History
open Finset Real
noncomputable section

namespace Contact
variable {m r : ℕ}

theorem label_upper (hb : scale m ≤ balance m r) :
    (labelBits m r:ℝ) ≤ 28/1000000*m + 5 * depth m r := by
  have hh := (depth_bounds hb).1
  unfold labelBits
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [Nat.floor_le (show 0 ≤ ((28/1000000:ℝ)*m + 5*depth m r)/2 by positivity)]

theorem W_sq (hb : scale m ≤ balance m r) :
    (W m r)^2 = m * depth m r := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (depth_bounds hb).1)

theorem W_upper (hb : scale m ≤ balance m r) :
    W m r ≤ 459/100000*m := by
  unfold W
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_left (depth_bounds hb).2 (Nat.cast_nonneg (α:=ℝ) m),
    sq_nonneg (m:ℝ)]

theorem linear_budget (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    103/100 * A m r + 5/2 * depth m r ≤ 418/10000 * W m r := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rcases le_total (W m r) (64/100000*m) with h|h
  · have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ W m r by unfold W; positivity)
    rw [← sq,W_sq hb] at hh
    have hl : depth m r ≤ 64/100000 * W m r := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [hh]
    linarith only [hl,A_le_W m r,show 0 ≤ W m r by unfold W; positivity]
  · have hh := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (W_upper hb))
    have hl : depth m r ≤ (523/100000)*W m r - 29376/10000000000*m := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [hh,W_sq hb]
    linarith only [hl,h,A_le m r,label_upper hb,hp]

theorem terminal_budget (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    D m r (horizon m r) + 5/2 * depth m r +
      220 * δ m r * D m r (horizon m r) + √(m:ℝ)/10000 ≤
      42/1000 * W m r + 2 := by
  have hi := (horizon_bounds hm hb).1
  have hd := (horizon_range hm hb hi le_rfl).1
  have hh := mul_le_mul_of_nonneg_right (δ_bounds hm hb).2 (zero_le_one.trans hd)
  linarith only [W_lower hb, Real.sqrt_nonneg (m:ℝ), D_terminal hm hb,hh,
    linear_budget hm hb,hd]

end Contact

open Contact

theorem Plan.width_terminal {m r : ℕ} (a : Plan m r)
    (hm : 10^24 ≤ m) (hr : r < m) (hb : scale m ≤ balance m r) :
    (2:ℝ)^(-(42/1000)*W m r) ≤ (a.state a.h).width := by
  have h := a.width_accumulated a.h a.h_pos le_rfl hm hr hb
  apply le_trans _ (le_trans (le_add_of_nonneg_left (RM.width_pos m r).le) h)
  rw [← D_pow m r a.h a.h_pos,kappa_eq hb,floorRate,← mul_div_assoc,
    le_div_iff₀ (by have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
                    positivity)]
  have hs : (400:ℝ)*m ≤ (2:ℝ)^(√(m:ℝ)/10000-242) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),le_div_iff₀ (by positivity)]
    apply le_trans _ (size_slack hm)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℝ)^(-(42/1000)*W m r)))
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [a.h_eq]
  have ht := terminal_budget hm hb
  unfold δ at ht
  linarith only [ht]

end
end RM.History
