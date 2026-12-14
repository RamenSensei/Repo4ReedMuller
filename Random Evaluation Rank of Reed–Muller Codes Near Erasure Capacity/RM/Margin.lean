import RM.MarginShift

/-! The two binomial margins in the central band, including both
orientations of an actual mixed minor. -/
namespace RM.History.Margin
open Finset Real Contact
noncomputable section

private theorem tangent {L s : ℝ} (hl : 0 ≤ L) (hs : 0 < s) (hu : s ≤ 1) :
    L^s ≤ 1-s*(1-L) := by
  rcases hl.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow hs.ne']
    linarith only [hu]
  let x := Real.log L
  have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1-s)*x)) hs.le
  have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-s*x)) (sub_nonneg.mpr hu)
  have hc : 1 ≤ s*Real.exp ((1-s)*x) + (1-s)*Real.exp (-s*x) := by
    linarith only [ha,hb]
  have hh := mul_le_mul_of_nonneg_right hc (Real.exp_pos (x*s)).le
  rw [one_mul,add_mul,mul_assoc s,mul_assoc (1-s),← Real.exp_add,← Real.exp_add,
    show (1-s)*x+x*s = x by ring, show -s*x+x*s = 0 by ring,Real.exp_zero] at hh
  unfold x at hh
  rw [Real.exp_log h] at hh
  rw [Real.rpow_def_of_pos h]
  linarith only [hh]

private theorem exp_drop {x c : ℝ} (h : x ≤ -c) (hc : 0 < c) :
    Real.exp x ≤ 1/(1+c) := by
  apply le_trans (Real.exp_le_exp.mpr h)
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [Real.add_one_le_exp c])

namespace Window
variable {m r : ℕ} (h : Window m r)
include h

theorem exponent_bounds :
    1 - 406/1000000 ≤ exponent m r ∧ exponent m r ≤ 1 := by
  have hd := h.dl
  have hp := h.mp
  have hu : (cellBits m r:ℝ) = 7*labelBits m r := by simp [cellBits]
  have hpos : 0 < (freeBits m r:ℝ)+cellBits m r := by
    linarith only [hd,hp,Nat.cast_nonneg (α:=ℝ) (cellBits m r)]
  rw [exponent,Overlap.rho,le_div_iff₀ hpos,div_le_iff₀ hpos]
  constructor
  · linarith only [hu,h.bu,h.len_real,hp]
  · linarith only [Nat.cast_nonneg (α:=ℝ) (cellBits m r)]

theorem positive : 0 < balance m r :=
  (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le h.middle

theorem small_power_margin {L : ℝ} (hl : 0 ≤ L)
    (hu : L ≤ Real.exp (-(927/1000000)*depth m r)*balance m r) :
    L ^ exponent m r ≤ (1-1/4000)*balance m r := by
  let l := depth m r
  let s := exponent m r
  have hl' : 1 ≤ l := depth_one h.middle
  have h₀ : 0 ≤ l := zero_le_one.trans hl'
  have hs : 1-406/1000000 ≤ s := h.exponent_bounds.1
  have h₁ : 0 ≤ s := by linarith only [hs]
  have he : balance m r = Real.exp (Real.log 2 * -l) := by
    rw [balance_rpow h.middle, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (Real.rpow_le_rpow hl hu h₁)
  change (Real.exp (-(927/1000000)*l)*balance m r)^s ≤ _
  rw [he,← Real.exp_add,← Real.exp_mul]
  let z := (-(927/1000000)*l + Real.log 2 * -l)*s - Real.log 2 * -l
  have hz : z ≤ -(5/10000) := by
    have hh := mul_le_mul_of_nonneg_right hs h₀
    have hh' := mul_le_mul_of_nonneg_left hh (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    have hh'' := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le h₀
    unfold z
    linarith only [hh,hh',hh'',hl']
  have hx : Real.exp z ≤ 1-1/4000 :=
    (exp_drop hz (by norm_num)).trans (by norm_num)
  rw [show (-(927/1000000)*l + Real.log 2 * -l)*s =
    z + Real.log 2 * -l by unfold z; ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le

theorem large_power_margin {L : ℝ} (hl : 0 ≤ L) (hu : L ≤ 1)
    (hc : balance m r ≤ Real.exp (-(737/1000000)*depth m r)*(1-L)) :
    L ^ exponent m r ≤ (1-balance m r)*(1-(1-L)/4000) ∧
      11 * balance m r/50000 ≤ (1-balance m r)-L := by
  have hz : -(737/1000000)*depth m r ≤ -(737/1000000) := by
    linarith only [depth_one h.middle]
  have hh : Real.exp (-(737/1000000)*depth m r) ≤ 1-730/1000000 :=
    (exp_drop hz (by norm_num)).trans (by norm_num)
  have hb := hc.trans (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hu))
  have hs := h.exponent_bounds
  have ht := tangent hl (show 0 < exponent m r by linarith only [hs.1]) hs.2
  have he := mul_le_mul_of_nonneg_right hs.1 (sub_nonneg.mpr hu)
  have ha := mul_nonneg h.positive.le (sub_nonneg.mpr hu)
  constructor <;> linarith only [hb,ht,he,ha,hu]

theorem margins {u t : ℕ} (hu : u = r ∨ u = m-1-r) (ht : Guard.level m r < t) :
    let L := tailLoss m r u t
    L ^ exponent m r ≤ rate m u * (1-(1-L)/4000) ∧
      11 * balance m r/50000 ≤ rate m u - L := by
  have hum : u < m := by have := h.order; omega
  have hr : balance m r = min (rate m u) (1-rate m u) := by
    rcases hu with rfl|rfl
    · rfl
    · rw [dual_rate h.order,sub_sub_cancel,min_comm]
      rfl
  have hp : 0 ≤ tailLoss m r u t := Overlap.rate_nonneg _ _
  have hl : tailLoss m r u t ≤ 1 := Overlap.rate_le_one _ _
  rcases le_total (rate m u) (1-rate m u) with hs|hs
  · rw [min_eq_left hs] at hr
    have hh := h.small_power_margin hp (h.small_tail hr.symm hum ht)
    have he := Real.self_le_rpow_of_le_one hp hl h.exponent_bounds.2
    have hf := mul_nonneg h.positive.le hp
    dsimp only
    rw [← hr]
    constructor <;> linarith only [hh,he,hf,h.positive]
  · rw [min_eq_right hs] at hr
    have hd : rate m (m-1-u) = balance m r := (dual_rate hum).trans hr.symm
    have hh := h.large_tail hd (by omega) ht
    rw [show m-1-(m-1-u) = u by omega] at hh
    dsimp only
    rw [show rate m u = 1-balance m r by linarith only [hr]]
    exact h.large_power_margin hp hl hh
end Window


theorem binomial {m r r₀ t : ℕ} (hm : 10^24 ≤ m) (hc : centralCut m ≤ balance m r)
    (hb : scale m ≤ balance m r) (h₀ : r₀ = r ∨ r₀ = m-1-r) (hr : r < m)
    (ht : Guard.level m r < t) :
    let L := Overlap.rate (freeBits m r) ((r₀:ℤ)-t)
    let R := rate m r₀
    L ^ (Overlap.rho (freeBits m r) (cellBits m r)) ≤ R*(1-(1-L)/4000) ∧
      11 * balance m r/50000 ≤ R-L :=
  (show Window m r from ⟨hm,hr,hb,hc⟩).margins h₀ ht

end
end RM.History.Margin
