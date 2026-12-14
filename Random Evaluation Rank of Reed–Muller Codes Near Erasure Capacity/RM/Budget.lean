import RM.Feasible

/-!
Numerical budget at the three added observation densities.
All inequalities hold for a single lower bound on m depending only on c.
-/
noncomputable section
namespace RM
open Real

private theorem reserve (c : ℝ) (hc : 0 < c) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    1000000 ≤ c^2/25600 * (N m:ℝ)^(1/500000:ℝ) := by
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt ((1000000:ℝ)*25600*1000000/c^2)
  refine ⟨m₀,fun m hm => ?_⟩
  have hh : (1000000:ℝ)*25600*1000000 ≤ m*c^2 :=
    ((div_le_iff₀ (by positivity)).mp (hm₀.le.trans (by exact_mod_cast hm)))
  rw [show (N m:ℝ)=(2:ℝ)^m by simp [N],
      Real.rpow_def_of_pos (by positivity), Real.log_pow]
  have hl := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)
  have he : (m:ℝ)/1000000 ≤ exp (m * log 2 * (1/500000:ℝ)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) m]
  linarith only [hh,mul_le_mul_of_nonneg_left he (sq_nonneg c)]

private theorem combined_cost {c n : ℝ} (hn : 0 < n) (x : ℝ) :
    n^x * (c * n^(-(1/50000:ℝ))/4)^2 / 1600 =
    c^2/25600 * n^(x-1/25000) := by
  rw [div_pow, mul_pow, ← Real.rpow_mul_natCast hn.le]
  push_cast
  rw [show -(1/50000:ℝ)*2 = -(1/25000:ℝ) by norm_num,
      sub_eq_add_neg,Real.rpow_add hn]
  ring

private theorem cost_lower {c n : ℝ} (hn : 1 ≤ n)
    (h : 1000000 ≤ c^2/25600*n^(1/500000:ℝ))
    {x y : ℝ} (hxy : y+1/500000 ≤ x-1/25000) :
    1000000 * n^y ≤ n^x * (c*n^(-(1/50000:ℝ))/4)^2 / 1600 := by
  have hn' := zero_lt_one.trans_le hn
  rw [combined_cost hn']
  apply le_trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn'.le _))
  rw [mul_assoc, ← Real.rpow_add hn']
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)


private theorem log_budget {n : ℝ} (hn : 1 ≤ n) :
    log n + log 2 ≤ 1000000*n^(1/500000:ℝ) := by
  have hn' := zero_lt_one.trans_le hn
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn' (1/500000))
  rw [Real.log_rpow hn'] at h
  linarith only [h, Real.log_two_lt_d9, Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/500000)]

private theorem ticks_power (m : ℕ) :
    (N m:ℝ)^(44/1000000:ℝ) ≤ (2:ℝ)^(44*m/1000000+1) := by
  rw [show (N m:ℝ)=(2:ℝ)^m by simp [N],
      ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast]
  have h : 44*m ≤ (44*m/1000000+1)*1000000 := by omega
  have h' : (44:ℝ)*m ≤ ((44*m/1000000+1:ℕ):ℝ)*1000000 := by exact_mod_cast h
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h'])

private theorem small_marks {c n w : ℝ} (hn : 1 ≤ n)
    (h : 1000000 ≤ c^2/25600*n^(1/500000:ℝ))
    (hw : n^(44/1000000:ℝ) ≤ w) :
    n * exp (-w*(c*n^(-(1/50000:ℝ))/4)^2 / 1600) ≤ 1/2 := by
  let v := c*n^(-(1/50000:ℝ))/4
  have hh := cost_lower hn h
    (by norm_num : (1/500000:ℝ)+1/500000 ≤ 44/1000000-1/25000)
  have he : log n + log 2 ≤ w*v^2 / 1600 :=
    (log_budget hn).trans (hh.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw (sq_nonneg v)) (by norm_num)))
  have hn' := zero_lt_one.trans_le hn
  change n * exp (-w*v^2 / 1600) ≤ 1/2
  conv_lhs => lhs; rw [← Real.exp_log hn']
  conv_rhs => rw [one_div, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_neg]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [he]


private theorem small_block {c n : ℝ} (hn : 1 ≤ n)
    (h : 1000000 ≤ c^2/25600*n^(1/500000:ℝ)) :
    2 * exp (-(n^(49736/100000:ℝ))*(c*n^(-(1/50000:ℝ))/4)^2 / 1600)
       ≤ exp (-(n^(4973/10000:ℝ))) := by
  have hh := cost_lower hn h
    (by norm_num : (4973/10000:ℝ)+1/500000 ≤ 49736/100000-1/25000)
  conv_lhs => lhs; rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hh, Real.log_two_lt_d9,
    Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 4973/10000)]

private theorem large_slack {c n : ℝ} (hn : 1 ≤ n)
    (h : 1000000 ≤ c^2/25600*n^(1/500000:ℝ)) :
    n/2 ≤ (n*(c*n^(-(1/50000:ℝ))/4))^2 := by
  have hh := cost_lower hn h
    (by norm_num : (1:ℝ)+1/500000 ≤ 2-1/25000)
  rw [Real.rpow_one, Real.rpow_two] at hh
  rw [mul_pow]
  linarith only [hh,hn]

theorem budget (c : ℝ) (hc : 0 < c) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    let n := (N m:ℝ)
    let v := c * n ^ (-(1/50000:ℝ)) / 4
    (n * Real.exp (-(2:ℝ)^(44*m/1000000+1) * v^2 / 1600) ≤ 1/2 ∧
     2 * Real.exp (-(n^(49736/100000:ℝ)) * v^2 / 1600) ≤ Real.exp (-(n^(4973/10000:ℝ))) ∧
     n / 2 ≤ (n * v)^2) := by
  obtain ⟨m₀,hm₀⟩ := reserve c hc
  refine ⟨m₀,fun m hm => ?_⟩
  have hn : (1:ℝ) ≤ N m := by
    rw [show (N m:ℝ)=(2:ℝ)^m by simp [N]]
    exact one_le_pow₀ (by norm_num)
  exact ⟨small_marks hn (hm₀ m hm) (ticks_power m), small_block hn (hm₀ m hm),
    large_slack hn (hm₀ m hm)⟩

end RM

