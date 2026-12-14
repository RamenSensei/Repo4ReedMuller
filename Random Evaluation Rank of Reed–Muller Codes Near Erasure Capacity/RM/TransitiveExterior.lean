import RM.Transitive

/-!
For rates beyond the stated central band a linear order increment fits
inside the retained binomial mass. The resulting bound is unconditional
and gives Square at the exponent used in the recovery theorem.
-/
namespace RM
open Real Iso
noncomputable section

/-- The smaller interval of rates for which a further argument is needed. -/
def centralCut (m : ℕ) := (N m:ℝ) ^ (-(1/8000000:ℝ))

namespace Transitive
variable {m r t : ℕ} {a B x : ℝ}

def ticks (m : ℕ) := 421*m/10000000

private theorem ticks_upper (m : ℕ) : (ticks m:ℝ) ≤ 421/10000000*m := by
  have hh : ticks m * 10000000 ≤ 421*m := Nat.div_mul_le_self _ _
  have ht : (ticks m:ℝ) * 10000000 ≤ 421*m := by exact_mod_cast hh
  linarith only [ht]

private theorem ticks_lower (m : ℕ) : 421/10000000*m ≤ (ticks m:ℝ) + 1 := by
  have hh : 421*m ≤ ticks m * 10000000 + 10000000 := by unfold ticks; omega
  have ht : (421:ℝ)*m ≤ ticks m * 10000000 + 10000000 := by exact_mod_cast hh
  linarith only [ht]

theorem ticks_error (hm : 5*10^23 ≤ m) : discardShift m (ticks m) ≤ scale m/10000000 := by
  have hm' : 5*(10:ℝ)^23 ≤ m := by exact_mod_cast hm
  let z := (m:ℝ)/200000000
  have hz : 0 ≤ z := by unfold z; positivity
  have he : z ≤ exp z := by linarith only [add_one_le_exp z]
  have hpoly : 128*(m:ℝ)*10000000 ≤ exp (↑(3:ℕ)*z) := by
    rw [exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ hz he 3)
    unfold z
    linarith only [mul_le_mul_of_nonneg_right hm' (sq_nonneg (m:ℝ)),
      mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α:=ℝ) m),Nat.cast_nonneg (α:=ℝ) m]
  rw [shift_eq, le_div_iff₀ (by norm_num), mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right hpoly (by positivity))
  rw [Real.rpow_def_of_pos (by norm_num),← exp_add, scale, show (N m:ℝ) = (2:ℝ)^m by simp [N],
    Real.rpow_def_of_pos (by positivity), log_pow,exp_le_exp]
  have hL := mul_le_mul_of_nonneg_right (ticks_lower m) (log_pos (by norm_num : (1:ℝ)<2)).le
  unfold z
  push_cast
  linarith only [hL, mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) m), Real.log_two_lt_d9.le,hm']

private theorem precise_ratio (hx : 0 ≤ x) (hx' : x ≤ 1/200) :
    -(1212/100)*((285/1000)*x) ≤ log (stepRatio ((285/1000)*x)) := by
  let y := (285/1000)*x
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 285/200000 := by unfold y; linarith only [hx']
  have hh : 0 < 1-6*y := by linarith only [hy']
  have hb : 0 < stepRatio y := div_pos hh (by positivity)
  apply le_trans _ (one_sub_inv_le_log_of_pos hb)
  change -(1212/100)*y ≤ 1 - (stepRatio y)⁻¹
  rw [stepRatio, inv_div, le_sub_comm, div_le_iff₀ hh]
  linarith only [mul_le_mul_of_nonneg_right hy' hy, hy]

private theorem precise_square (hx : 294/1000000 ≤ x) (hx' : x ≤ 1/200)
    (ha : 0 < a) (he : x^2*m = -log a) (hlog : log a ≤ -100000) :
    6/5*a ≤ (stepRatio ((285/1000)*x) ^ ticks m)^2 := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hb := (ratio_bounds (x:=(285/1000)*x) (by positivity) (by linarith only [hx'])).1
  have hu : 6/5 ≤ exp (-(1/200)*log a) := by
    linarith only [add_one_le_exp (-(1/200)*log a),hlog]
  refine (mul_le_mul_of_nonneg_right hu ha.le).trans ?_
  conv_lhs => rhs; rw [← exp_log ha]
  rw [← exp_add, ← exp_log (pow_pos (pow_pos hb (ticks m)) 2), log_pow, log_pow, exp_le_exp]
  push_cast
  have ht : (ticks m:ℝ) ≤ 1433/10000*(x*m) := by
    linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) m),
      ticks_upper m,Nat.cast_nonneg (α:=ℝ) m]
  linarith only [mul_le_mul_of_nonneg_left (precise_ratio hx0 hx')
    (Nat.cast_nonneg (α:=ℝ) (ticks m)),mul_le_mul_of_nonneg_right ht hx0,he,hlog]

private theorem precise_retention (hx : 294/1000000 ≤ x) (hx' : x ≤ 1/200)
    (ha : 0 < a) (he : x^2*m = -log a) (hlog : log a ≤ -100000) (r : ℕ) :
    (1-rate m r-a/100) * stepRatio ((285/1000)*x) ^ ticks m ≤ 1-rate m (r+ticks m) := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  let z := (1/2+(71/100)*x)*m
  have hu : Feasible.upper m z ≤ a/100 := by
    refine le_trans (Feasible.tail m (show 0 ≤ (71/100)*x by positivity) le_rfl) ?_
    rw [← exp_log (by positivity : 0 < a/100),log_div ha.ne' (by norm_num),exp_le_exp]
    linarith only [he,hlog,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  have hy : 0 ≤ (285/1000)*x := by positivity
  have hy' : (285/1000)*x ≤ 1/200 := by linarith only [hx']
  have hz : z + ticks m ≤ (1/2+3*((285/1000)*x))*m := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) m),
      ticks_upper m,Nat.cast_nonneg (α:=ℝ) m]
  have hw := shift_sum m r (ticks m) hy hy' hz
  rw [Feasible.upper_eq,Feasible.upper_eq] at hw
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hu _)
    (pow_nonneg (ratio_bounds hy hy').1.le _)) hw

theorem exterior_window (hm : 5*10^23 ≤ m) (ha : scale m ≤ a) (ha' : a ≤ centralCut m) :
    ∃ B, Window m a (ticks m) B := by
  have hm' : 5*(10:ℝ)^23 ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith only [hm']
  have ha0 := (Real.rpow_pos_of_pos (N_pos_cast m) (-(21/1000000:ℝ))).trans_le ha
  have h0 : -(m:ℝ)/40000 ≤ log a := by
    have hh := log_le_log (show 0 < scale m by exact Real.rpow_pos_of_pos (N_pos_cast _) _) ha
    rw [scale,log_rpow (N_pos_cast m),show (N m:ℝ) = (2:ℝ)^m by simp [N],log_pow] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hm0.le,hm0]
  have h1 : (294/1000000:ℝ)^2*m ≤ -log a := by
    have hh := log_le_log ha0 ha'
    rw [centralCut,log_rpow (N_pos_cast m),show (N m:ℝ) = (2:ℝ)^m by simp [N],log_pow] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hm0.le,hm0]
  have hl : log a ≤ -100000 := by linarith only [h1,hm']
  let x := √(-log a / m)
  have hx : 294/1000000 ≤ x := Real.le_sqrt_of_sq_le ((le_div_iff₀ hm0).mpr h1)
  have hx' : x ≤ 1/200 := by
    refine sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ hm0).mpr ?_⟩
    linarith only [h0]
  have he : x^2*m = -log a := by
    unfold x
    rw [sq_sqrt (div_nonneg (by linarith only [hl]) hm0.le), div_mul_cancel₀ _ hm0.ne']
  obtain ⟨hb,hb',_⟩ := ratio_bounds (x:=(285/1000)*x) (by linarith only [hx])
    (by linarith only [hx'])
  refine ⟨stepRatio ((285/1000)*x) ^ ticks m,pow_pos hb _,pow_le_one₀ hb.le hb',
    precise_square hx hx' ha0 he hl,precise_retention hx hx' ha0 he hl,
    (ticks_error hm).trans (div_le_div_of_nonneg_right ha (by norm_num)),?_⟩
  rw [one_div,log_inv,log_div ha0.ne' (by norm_num)]
  linarith only [h0,hm',log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]


private theorem window_square (hm : 5*10^23 ≤ m) (w : Window m a (ticks m) B)
    (ha : scale m ≤ a) (hr : r < m) (h : rate m r + a ≤ 1)
    (hg : ∀ i, iid (rate m r) (marked m r (ticks m) i) ≤ 1-a/100) : Square m r := by
  have ha0 : 0 < a := (show 0 < scale m by exact Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le ha
  have hΔ : 0 ≤ discardShift m (ticks m) := by unfold discardShift; positivity
  have hh : rate m r + discardShift m (ticks m) ≤ 1 := by linarith only [h,ha0,w.small]
  have hp := (rate_mem m r).1
  have hh' := (mean_of_mark hp hh (by positivity) w.logs hg).trans (mass_error hm)
  have hc := mean_lipschitz hr hp (le_add_of_nonneg_right hΔ) hh
  rw [add_sub_cancel_left] at hc
  have hm0 : 1 ≤ (N m:ℝ) := by
    rw [show (N m:ℝ) = (2:ℝ)^m by simp [N]]
    exact one_le_pow₀ (by norm_num)
  have hlarge : 1 ≤ (N m:ℝ) * scale m := by
    rw [scale_mul]
    exact Real.one_le_rpow hm0 (by norm_num)
  rw [Square,← scale_mul]
  linarith only [hh',hc,hlarge,mul_le_mul_of_nonneg_left (ticks_error hm) (N_pos_cast m).le]

theorem low_exterior (hm : 5*10^23 ≤ m) (ha : scale m ≤ rate m r)
    (ha' : rate m r ≤ centralCut m) (hl : rate m r ≤ 1/2) : Square m r := by
  obtain ⟨B,w⟩ := exterior_window hm ha ha'
  have ha0 := (show 0 < scale m by exact Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le ha
  have hr := order_lt (show rate m r < 1 by linarith only [hl])
  rcases w.orientation ha0 hl rfl with h | h
  · exact window_square hm w ha hr (by linarith only [hl]) h
  · rw [Square,critical_duality hr]
    exact window_square hm w ha (by omega) (by rw [dual_rate hr]; linarith only)
      (by rw [dual_rate hr]; exact h)

end Transitive

/-- An unconditional finite bound outside a narrower central band. -/
theorem square_exterior {m r : ℕ} (hm : 5*10^23 ≤ m) (h : balance m r ≤ centralCut m) :
    Square m r := by
  have hs : 0 < scale m := by exact Real.rpow_pos_of_pos (N_pos_cast _) _
  rcases le_total (balance m r) (scale m) with hl | hl
  · exact square_of_small _ _ (by linarith only [hl,hs])
  rcases le_total (rate m r) (1-rate m r) with hv | hv
  · rw [balance,min_eq_left hv] at h hl
    exact Transitive.low_exterior hm hl h (by linarith only [hv])
  · rw [balance,min_eq_right hv] at h hl
    have hr := Transitive.order_lt (show rate m r < 1 by linarith only [hl,hs])
    rw [Square,critical_duality hr]
    exact Transitive.low_exterior hm (by rw [dual_rate hr]; exact hl)
      (by rw [dual_rate hr]; exact h) (by rw [dual_rate hr]; linarith only [hv])

theorem transitive_exterior (c : ℝ) (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, balance m r ≤ centralCut m → AtOrder m r c := by
  obtain ⟨u,hu⟩ := recovery_from_mean c hc
  exact ⟨max u (5*10^23),fun m hm r hr hb => hu m ((le_max_left _ _).trans hm) r hr
    (square_exterior ((le_max_right _ _).trans hm) hb)⟩

/-- An optional reduction to the remaining low-rate part of the central band. -/
theorem scaling_of_central (h : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ r < m, centralCut m < rate m r → rate m r ≤ 1/2 → Square m r) :
    UniformScaling := by
  obtain ⟨u,hu⟩ := h
  apply scaling_of_lower
  refine ⟨max u (5*10^23),fun m hm r hr _ hh => ?_⟩
  rcases le_or_gt (rate m r) (centralCut m) with hl|hl
  · exact square_exterior ((le_max_right _ _).trans hm) ((min_le_left _ _).trans hl)
  · exact hu m ((le_max_left _ _).trans hm) r hr hl hh

end
end RM

