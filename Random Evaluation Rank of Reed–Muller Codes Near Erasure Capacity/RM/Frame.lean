import RM.SignedBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Numerical bounds valid at every deletion index. The starting width has
enough slack for the quadratic Taylor error. There is no upper bound on the
order imposed here apart from the balance inequality. -/
namespace RM.History
open Real
noncomputable section
variable {m r : ℕ}

theorem depth_bounds (h : scale m ≤ balance m r) :
    0 ≤ depth m r ∧ depth m r ≤ (21/1000000:ℝ)*m := by
  have hp := rate_mem m r
  have h0 : 0 < scale m := Real.rpow_pos_of_pos (N_pos_cast _) _
  have h1 : balance m r ≤ 1 := (min_le_left _ _).trans hp.2
  have hl := Real.log_le_log h0 h
  rw [scale,Real.log_rpow (N_pos_cast m),show (N m:ℝ) = (2:ℝ)^m by simp [N],
      Real.log_pow] at hl
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos (h0.le.trans h) h1)) h2.le,
    (div_le_iff₀ h2).mpr (by linarith only [hl])⟩

theorem label_bounds (hm : 2000000 ≤ m) (h : scale m ≤ balance m r) :
    (27/1000000:ℝ)*m ≤ labelBits m r ∧
      (labelBits m r : ℝ) ≤ (133/1000000:ℝ)*m := by
  obtain ⟨h0,h1⟩ := depth_bounds h
  have fm : (2000000:ℝ) ≤ m := by exact_mod_cast hm
  let z := ((28/1000000 : ℝ) * m + 5 * depth m r) / 2
  have ht := Nat.lt_floor_add_one z
  have hl := Nat.floor_le (show 0 ≤ z by unfold z; positivity)
  unfold z at ht hl
  unfold labelBits
  rw [Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith only [ht,hl,h0,h1,fm]

theorem tau_scale (hm : 2000000 ≤ m) (h : scale m ≤ balance m r) (i : ℕ) :
    (2:ℝ)^((m:ℝ)/2000000) ≤ M m r * width m r * τ m r i := by
  obtain ⟨h0,h1⟩ := label_bounds hm h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : (labelBits m r : ℝ)/m ≤ 133/1000000 := (div_le_iff₀ hm').mpr h1
  have hM : 0 < M m r := by unfold M; positivity
  have hd : log (M m r / ((i:ℝ)+1)) / log 2 ≤ labelBits m r := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    have hu := Real.log_le_log (div_pos hM (show (0:ℝ) < i+1 by positivity))
      (div_le_self hM.le (by simp))
    unfold M at hu ⊢
    rwa [Real.log_pow] at hu
  have hpr : ((labelBits m r : ℝ) / m) * (log (M m r / ((i:ℝ)+1)) / log 2)
        ≤ (133/1000000:ℝ)*labelBits m r :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans
      (mul_le_mul_of_nonneg_right he (by positivity))
  unfold τ width
  rw [show M m r = (2:ℝ)^(labelBits m r:ℝ) by simp [M],
    ← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold M at hpr
  rw [Real.rpow_natCast]
  linarith only [hpr,h0,hm']

/-- A coarse sufficient cutoff, used only inside an eventual assertion. -/
theorem error_scale (hm : 10^24 ≤ m) (h : scale m ≤ balance m r) (i : ℕ)
    {w : ℝ} (hw : width m r ≤ w) :
    100 * (m:ℝ)^2 ≤ M m r * w * τ m r i := by
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hτ : 0 ≤ τ m r i := by unfold τ; positivity
  have hM : 0 ≤ M m r := by unfold M; positivity
  refine le_trans ?_ ((tau_scale (by omega) h i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hM) hτ))
  let t := (m:ℝ)/10000000
  have h1 : t ≤ exp t := by linarith only [Real.add_one_le_exp t]
  have h2 : (100:ℝ)*m^2 ≤ t^3 := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hm' (sq_nonneg (m:ℝ)),sq_nonneg (m:ℝ)]
  apply le_trans (h2.trans (pow_le_pow_left₀ (by unfold t; positivity) h1 3))
  rw [← Real.exp_nat_mul,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp]
  unfold t
  push_cast
  linarith only [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hm0,hm0]

end
end RM.History
