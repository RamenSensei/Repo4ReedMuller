import RM.ContactDrift
import RM.GuardPath
import RM.TransitiveExterior

/-! Margins for the label cutoff. Centered changes of block length are
estimated by an exact difference of two neighboring masses. -/
namespace RM.History.Margin
open Finset Real Contact
noncomputable section

def atom (n j : ℕ) := (n.choose j:ℝ) / (N n:ℝ)
theorem atom_nonneg (n j : ℕ) : 0 ≤ atom n j := div_nonneg (by positivity) (N_pos_cast _).le

theorem cdf_sum (n j : ℕ) : rate n j = ∑ i ∈ range (j+1), atom n i := by
  rw [rate,dim_formula,Nat.cast_sum]
  simp only [atom,div_eq_mul_inv,← sum_mul]

@[simp] theorem cdf_zero (n : ℕ) : rate n 0 = atom n 0 := by
  rw [cdf_sum]
  simp

theorem cdf_succ (n j : ℕ) : rate n (j+1) = rate n j + atom n (j+1) := by
  rw [cdf_sum,cdf_sum,sum_range_succ]

theorem atom_ratio {n j : ℕ} (hj : j ≤ n) :
    atom n (j+1) * ((j:ℝ)+1) = atom n j * ((n:ℝ)-j) := by
  have he : (n.choose (j+1):ℝ)*((j+1:ℕ):ℝ) = (n.choose j:ℝ)*((n-j:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  rw [Nat.cast_sub hj,Nat.cast_succ] at he
  rw [atom,atom,div_mul_eq_mul_div,div_mul_eq_mul_div,he]

theorem atom_step (n j : ℕ) :
    atom (n+1) (j+1) = (atom n j + atom n (j+1))/2 := by
  simp only [atom,N,Nat.choose_succ_succ',Nat.cast_add,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem cdf_step (n j : ℕ) :
    rate (n+1) (j+1) = (rate n j + rate n (j+1))/2 := by
  induction j with
  | zero =>
    rw [cdf_succ,cdf_succ,cdf_zero,cdf_zero,atom_step]
    simp only [atom,N,Nat.choose_zero_right,Nat.cast_one,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    ring
  | succ j ih =>
    rw [cdf_succ (n+1),ih,atom_step,cdf_succ n (j+1),cdf_succ n j]
    ring

theorem cdf_change (n j : ℕ) :
    rate (n+2) (j+1) = rate n j + (atom n (j+1)-atom n j)/4 := by
  rw [cdf_step (n+1) j,cdf_succ (n+1) j,atom_step]
  have h := cdf_step n j
  rw [cdf_succ (n+1) j,atom_step,cdf_succ n j] at h
  linarith only [h]

theorem cdf_mono (n : ℕ) : Monotone (rate n) := by
  intro i j h
  have hh := Contact.rate_mono n (show (i:ℤ) ≤ j by exact_mod_cast h)
  rw [Overlap.code_rate,Overlap.code_rate] at hh
  exact hh

theorem cdf_half {m r : ℕ} (hr : r < m) (hh : rate m r ≤ 1/2) :
    (r:ℝ) ≤ (m:ℝ)/2 := by
  have hx : r ≤ m-1-r := by
    by_contra! h
    let j := m-1-r
    have hu : rate m (j+1) ≤ rate m r := cdf_mono m h
    rw [cdf_succ] at hu
    have hd : rate m j = 1-rate m r := dual_rate hr
    have ha : 0 < atom m (j+1) := div_pos
      (Nat.cast_pos.mpr (Nat.choose_pos (show j+1 ≤ m by omega))) (N_pos_cast _)
    linarith only [hu,hd,ha,hh]
  have h : 2*(r:ℝ) ≤ m := by exact_mod_cast (show 2*r ≤ m by omega)
  linarith only [h]

/-- Comparison with a geometric series to the left of the mode. -/
theorem geometric (n : ℕ) {h : ℝ} (_hh : 0 ≤ h) (hh' : h ≤ 1)
    (j : ℕ) (hj : j ≤ n)
    (hc : (j:ℝ) ≤ (1-h)*((n:ℝ)-j+1)) :
    h * rate n j ≤ atom n j := by
  induction j with
  | zero =>
    rw [cdf_zero]
    exact mul_le_of_le_one_left (atom_nonneg _ _) hh'
  | succ j ih =>
    rw [Nat.cast_succ] at hc
    have hj' : j ≤ n := by omega
    have hp : (0:ℝ) < (n:ℝ)-j := by
      exact sub_pos.mpr (by exact_mod_cast (show j < n by omega))
    have ih' := ih hj' (by linarith only [hc,hh'])
    have hr : atom n j ≤ (1-h)*atom n (j+1) := by
      apply le_of_mul_le_mul_right _ hp
      rw [← atom_ratio hj']
      have hm := mul_le_mul_of_nonneg_left hc (atom_nonneg n (j+1))
      linarith only [hm]
    rw [cdf_succ]
    linarith only [hr,ih']


variable {m r : ℕ}

def ε (m r : ℕ) := W m r / m
def e (m r : ℕ) := ⌊31/10000 * W m r⌋₊

structure Window (m r : ℕ) : Prop where
  size : 10^24 ≤ m
  order : r < m
  middle : scale m ≤ balance m r
  central : centralCut m ≤ balance m r

namespace Window
variable (h : Window m r)
include h

theorem mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := h.size; omega)
theorem large : (10:ℝ)^24 ≤ m := by exact_mod_cast h.size
theorem sq_large : (10:ℝ)^12 ≤ √(m:ℝ) := square_lower h.size
theorem sq_pos : 0 < √(m:ℝ) := Real.sqrt_pos.mpr h.mp
theorem sq_eq : (√(m:ℝ))^2 = m := Real.sq_sqrt h.mp.le
theorem wp : 0 < W m r := h.sq_pos.trans_le (W_lower h.middle)
theorem wl : (10:ℝ)^12 ≤ W m r := h.sq_large.trans (W_lower h.middle)
theorem depth_upper : depth m r ≤ (1/8000000:ℝ)*m := by
  have hp : 0 < centralCut m := Real.rpow_pos_of_pos (N_pos_cast _) _
  have hl := Real.log_le_log hp h.central
  rw [centralCut,Real.log_rpow (N_pos_cast m),show (N m:ℝ) = (2:ℝ)^m by simp [N],
      Real.log_pow] at hl
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact (div_le_iff₀ h2).mpr (by linarith only [hl])

theorem wu : W m r ≤ (1/2500:ℝ)*m := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_left h.depth_upper h.mp.le,sq_nonneg (m:ℝ)]

theorem ep : 0 < ε m r := div_pos h.wp h.mp
theorem eu : ε m r ≤ 1/2500 := (div_le_iff₀ h.mp).mpr h.wu
theorem em : ε m r * m = W m r := div_mul_cancel₀ _ h.mp.ne'
theorem ew : ε m r * W m r = depth m r := by
  rw [ε,div_mul_eq_mul_div,← sq,W_sq h.middle,mul_div_cancel_left₀ _ h.mp.ne']

theorem bu : (labelBits m r:ℝ) ≤ 29/1000000*m := by
  linarith only [label_upper h.middle,h.depth_upper,h.mp]

theorem bl : (27/1000000:ℝ)*m ≤ labelBits m r := (label_bounds (by have := h.size; omega) h.middle).1

theorem len : freeBits m r + labelBits m r = m := by
  exact Nat.sub_add_cancel (by
    exact_mod_cast (show (labelBits m r:ℝ) ≤ m by linarith only [h.bu,h.mp]))

theorem len_real : (freeBits m r:ℝ) + labelBits m r = m := by exact_mod_cast h.len

theorem dl : 999/1000 * (m:ℝ) ≤ freeBits m r := by linarith only [h.len_real,h.bu,h.mp]

theorem A_eq : A m r = 39/1000 * W m r := by
  apply min_eq_left
  linarith only [h.wu,h.bl,h.mp]

theorem el : 309/100000 * W m r ≤ e m r := by
  unfold e
  linarith only [Nat.lt_floor_add_one (31/10000 * W m r),h.wl]

theorem eh : (e m r:ℝ) ≤ 31/10000 * W m r :=
  Nat.floor_le (mul_nonneg (by norm_num) h.wp.le)

theorem shift {t : ℕ} (ht : Guard.level m r < t) :
    labelBits m r / 2 + e m r ≤ t := by
  have h₀ : (labelBits m r:ℝ)/2 + 8/100*A m r < t :=
    Nat.lt_of_floor_lt ht
  have hh : ((labelBits m r / 2:ℕ):ℝ)*2 ≤ labelBits m r := by
    exact_mod_cast Nat.div_mul_le_self (labelBits m r) 2
  rw [h.A_eq] at h₀
  exact_mod_cast (show ((labelBits m r / 2:ℕ):ℝ) + (e m r:ℝ) ≤ t by
    linarith only [h₀,hh,h.eh,h.wp])
end Window

end
end RM.History.Margin
