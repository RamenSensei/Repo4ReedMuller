import RM.MarginLength

/-! A lower hazard bound for the smaller binomial tail. The near-center
argument uses a finite recurrence and avoids Stirling asymptotics. -/
namespace RM.History.Margin
open Finset Real Contact
noncomputable section

namespace Window
variable {m r : ℕ} (h : Window m r)
include h

theorem near_base {j : ℕ} (hj : (j:ℝ) ≤ (m:ℝ)/2 - 1/2*√(m:ℝ)) :
    rate m j ≤ 52/100*√(m:ℝ) * atom m j := by
  let c := 52/100*√(m:ℝ)
  have hc : 1 ≤ c := by unfold c; linarith only [h.sq_large]
  have hp := zero_lt_one.trans_le hc
  have hjm : j ≤ m := by
    exact_mod_cast (show (j:ℝ) ≤ m by linarith only [hj,h.sq_pos,h.mp])
  have hg : (j:ℝ) ≤ (1-1/c)*(m-j+1) := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc c, mul_sub c, mul_one, mul_one_div, div_self hp.ne']
    have hh := mul_le_mul_of_nonneg_left
      (show √(m:ℝ)+1 ≤ m-2*(j:ℝ)+1 by linarith only [hj])
      (show 0 ≤ c-1/2 by linarith only [hc])
    unfold c at hh ⊢
    linarith only [hh,h.sq_eq,h.sq_large,h.mp]
  have hz := geometric m (show 0 ≤ 1/c by positivity) (one_div_le_one_div_of_le zero_lt_one hc
    |>.trans_eq (by norm_num)) j hjm hg
  rw [one_div, inv_mul_le_iff₀ hp] at hz
  exact hz

theorem near_step {j : ℕ} (hj : (j:ℝ)+1 ≤ (m:ℝ)/2 + 11/1000*√(m:ℝ)) :
    √(m:ℝ)*(atom m j - atom m (j+1)) ≤ 5/100 * atom m (j+1) := by
  have hl : 49/100*(m:ℝ) ≤ m-j := by linarith only [hj,square_scale h.size,h.sq_pos]
  have hp : (0:ℝ) < m-(j:ℝ) := by linarith only [hl,h.mp]
  have hjm : j ≤ m := by exact_mod_cast (sub_pos.mp hp).le
  have hh : √(m:ℝ)*(2*(j:ℝ)+1-m) ≤ 5/100*(m-j) := by
    have hu := mul_le_mul_of_nonneg_left hj h.sq_pos.le
    linarith only [hu,h.sq_eq,hl,h.mp,h.sq_pos]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,sub_mul,← atom_ratio hjm]
  linarith only [mul_le_mul_of_nonneg_right hh (atom_nonneg m (j+1))]

theorem near_iter (k j : ℕ) (hk : (k:ℝ) ≤ 53/100*√(m:ℝ))
    (hj : (j:ℝ) ≤ (m:ℝ)/2 - 1/2*√(m:ℝ) + k)
    (hu : (j:ℝ) ≤ (m:ℝ)/2 + 11/1000*√(m:ℝ)) :
    rate m j ≤ (52/100*√(m:ℝ) + 11/10*k) * atom m j := by
  induction k generalizing j with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero] at hj ⊢
    exact h.near_base hj
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    cases j with
    | zero =>
      rw [cdf_zero]
      exact le_mul_of_one_le_left (atom_nonneg _ _) (by
        linarith only [h.sq_large,Nat.cast_nonneg (α:=ℝ) k])
    | succ j =>
      rw [Nat.cast_succ,Nat.cast_succ] at hj
      rw [Nat.cast_succ] at hu
      have hh := ih j (by linarith only [hk]) (by linarith only [hj]) (by linarith only [hu])
      let c := 52/100*√(m:ℝ) + 11/10*k
      have hl : 0 ≤ c := by unfold c; positivity
      have hc : c ≤ 2*√(m:ℝ) := by unfold c; linarith only [hk,h.sq_pos]
      have he := h.near_step hu
      have hx : c * (atom m j - atom m (j+1)) ≤ 1/10*atom m (j+1) := by
        rcases le_total (atom m j) (atom m (j+1)) with ht|ht
        · exact (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr ht)).trans
            (mul_nonneg (by norm_num) (atom_nonneg _ _))
        · linarith only [he,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr ht)]
      unfold c at hx
      rw [cdf_succ]
      linarith only [hh,hx]

theorem near_ratio {j : ℕ} (hu : (j:ℝ) ≤ (m:ℝ)/2 + 11/1000*√(m:ℝ)) :
    rate m j ≤ 112/100*√(m:ℝ) * atom m j := by
  let k := ⌈52/100 * √(m:ℝ)⌉₊
  have hl : 52/100 * √(m:ℝ) ≤ k := Nat.le_ceil _
  have hh : (k:ℝ) < 52/100 * √(m:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hk : (k:ℝ) ≤ 53/100*√(m:ℝ) := by linarith only [hh,h.sq_large]
  apply le_trans (h.near_iter k j hk (by linarith only [hu,hl,h.sq_pos]) hu)
  exact mul_le_mul_of_nonneg_right (by linarith only [hk,h.sq_pos]) (atom_nonneg _ _)


theorem far_distance {q : ℕ} (hq : rate m q = balance m r) (hl : 8 ≤ depth m r) :
    (q:ℝ) ≤ (m:ℝ)/2 - 1/10*W m r := by
  by_contra! hno
  let t := ⌈1/10*W m r + √(m:ℝ) + 1⌉₊
  have ht : 1/10*W m r + √(m:ℝ) + 1 ≤ t := Nat.le_ceil _
  have ht' : (t:ℝ) < 1/10*W m r + √(m:ℝ) + 1 + 1 :=
    Nat.ceil_lt_add_one (by have := h.wp; positivity)
  have hs : √(m:ℝ) ≤ 355/1000*W m r := by
    have hh := mul_le_mul_of_nonneg_left hl h.mp.le
    nlinarith only [hh,h.sq_eq,W_sq h.middle,h.wp,h.mp,h.sq_pos]
  have hu : (t:ℝ) + 1 ≤ 46/100 * W m r := by linarith only [ht',hs,h.wl]
  have hz : (m:ℝ)-q-1 ≤ m/2-√(m:ℝ)+t := by linarith only [ht,hno]
  have he := shift_lower m t h.mp (by linarith only [hu,h.wu,h.mp]) hz
  have hh : rate m q = Feasible.upper m (m-(q:ℝ)-1) := by
    change (K m q:ℝ) / N m = _
    rw [← Overlap.code_rate,rate_upper]
    push_cast
    rfl
  rw [← hh,hq,balance_rpow h.middle, show (1/4:ℝ)=(2:ℝ)^(-(2:ℝ)) by norm_num,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← Real.exp_add,Real.exp_le_exp] at he
  have hc : 17/8*(t:ℝ)*(t+1)/m ≤ 46/100*depth m r := by
    rw [div_le_iff₀ h.mp]
    linarith only [pow_le_pow_left₀ (by positivity) hu 2,W_sq h.middle,
      Nat.cast_nonneg (α:=ℝ) t, mul_nonneg h.mp.le (depth_bounds h.middle).1]
  rw [neg_mul,neg_mul,neg_div] at he
  linarith only [he,hc,hl,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
    (depth_bounds h.middle).1,Real.log_two_lt_d9.le]

theorem hazard {q j : ℕ} (hq : rate m q = balance m r) (hqm : q < m)
    (hj : j ≤ q + e m r) :
    3/10 * ε m r * rate m j ≤ atom m j := by
  have hj' : (j:ℝ) ≤ q+(e m r:ℝ) := by exact_mod_cast hj
  rcases le_total (depth m r) 8 with hl|hl
  · have hh : rate m q ≤ 1/2 := by
      rw [hq]
      linarith only [show balance m r ≤ rate m r from min_le_left _ _,
        show balance m r ≤ 1-rate m r from min_le_right _ _]
    have hq' := cdf_half hqm hh
    have hw : W m r ≤ 29/10 * √(m:ℝ) := by
      nlinarith only [W_sq h.middle,h.sq_eq,h.wp,h.sq_pos,
        mul_le_mul_of_nonneg_left hl h.mp.le,h.mp]
    have hu : (j:ℝ) ≤ (m:ℝ)/2 + 11/1000*√(m:ℝ) := by
      linarith only [hj',hq',h.eh,hw,h.sq_pos]
    have hx : ε m r * √(m:ℝ) ≤ 29/10 := by
      apply le_of_mul_le_mul_right _ h.sq_pos
      rw [mul_assoc,← sq,h.sq_eq,h.em]
      exact hw
    have hne := h.near_ratio hu
    linarith only [mul_le_mul_of_nonneg_left hne h.ep.le,
      mul_le_mul_of_nonneg_right hx (atom_nonneg m j),atom_nonneg m j]
  · have hu : (j:ℝ) ≤ (m:ℝ)/2 - 9/100*W m r := by
      linarith only [h.far_distance hq hl,h.eh,hj',h.wp]
    have hjm : j ≤ m := by
      exact_mod_cast (show (j:ℝ) ≤ m by linarith only [hu,h.mp,h.wp])
    have hh : 3/10*ε m r ≤ 1 := by linarith only [h.eu]
    apply geometric m (mul_nonneg (by norm_num) h.ep.le) hh j hjm
    have hs := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2-3/10*ε m r by linarith only [hh])
    have hc := mul_le_mul_of_nonneg_right h.eu h.wp.le
    linarith only [hs,hc,h.em,h.wp,hh]

end Window
end
end RM.History.Margin
