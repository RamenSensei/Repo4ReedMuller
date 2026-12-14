import RM.TransitiveShift

/-!
A uniform linear comparison of binomial tails. The coefficient is the
square root of the odds. This makes the order-dependent terms cancel
when the two orientations are combined. The proof compares individual
atoms with a single exponential majorant for the positive part.
-/
namespace RM.Window
open Real Finset Feasible Overlap RM.Transitive
noncomputable section

structure Tilt (d : ℕ) (p : ℝ) (t : ℕ) (q : ℝ) : Prop where
  dim : 0 < (d:ℝ)
  positive : 0 < p
  half : p ≤ 1/2
  qpos : 0 < q
  odds : q^2*(1-p) = p
  small : (t:ℝ)^2 ≤ 12/1000*(-log p)*d
  large : -3 * log p + 11 ≤ 33/100*t

variable {d t : ℕ} {p q : ℝ}

theorem Tilt.qle (h : Tilt d p t q) : q ≤ 1 := by
  by_contra! hno
  have hs := mul_pos (sub_pos.mpr hno) (show 0 < 1-p by linarith only [h.half])
  have hu : q ≤ q^2 := by linarith only [mul_le_mul_of_nonneg_left hno.le h.qpos.le]
  linarith only [h.odds,h.half,hs,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ 1-p by linarith only [h.half])]

private theorem sixth (z : ℝ) (hz : 0 ≤ z) : z ≤ 1 + z^6/12 := by
  let a := (23/20:ℝ)
  have ha : 0 < a := by unfold a; norm_num
  have h := mul_nonneg (sq_nonneg (z-a))
    (show 0 ≤ z^4+2*a*z^3+3*a^2*z^2+4*a^3*z+5*a^4 by positivity)
  unfold a at h
  linarith only [h,hz]

private theorem young (hq : 0 ≤ q) (y : ℝ) :
    q ≤ exp (-y) + (q^6/12) * exp (5*y) := by
  have hz := sixth (q*exp y) (by positivity)
  have hs := mul_le_mul_of_nonneg_right hz (exp_pos (-y)).le
  rw [mul_pow,← exp_nat_mul,mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one,
    add_mul,one_mul,div_mul_eq_mul_div,mul_assoc,← exp_add] at hs
  rw [show (↑(6:ℕ):ℝ)*y + -y = 5*y by push_cast; ring] at hs
  linarith only [hs]

def tiltValue (d t i : ℕ) := exp (11*t/d*(2*(i:ℝ) - ((d:ℝ)-2*t)))

private theorem large_point (h : Tilt d p t q) {x : ℝ} (hx : 1/200 < x) :
    q ≤ q^6/12 * exp (66*t*x) := by
  have h₁ : p ≤ q^2 := by linarith only [h.odds,mul_nonneg (sq_nonneg q) h.positive.le]
  have h₂ : p^3 ≤ q^6 := by simpa only [← pow_mul] using pow_le_pow_left₀ h.positive.le h₁ 3
  apply h.qle.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂
    (by norm_num : (0:ℝ) ≤ 12)) (exp_pos _).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  conv_rhs => lhs; lhs; rw [← exp_log h.positive]
  rw [← exp_nat_mul,← exp_add,one_mul,← exp_log (by norm_num : (0:ℝ)<12),exp_le_exp]
  push_cast
  linarith only [h.large,mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg (α:=ℝ) t),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]

theorem Tilt.atom (h : Tilt d p t q) (i : ℕ) :
    q * (d.choose i:ℝ) ≤ (d.choose (i+t):ℝ) +
      (q^6/12) * (d.choose i:ℝ) * tiltValue d t i := by
  let x := (((i:ℝ)+t)-d/2)/(3*d)
  have hd := h.dim
  have he : (i:ℝ)+t = (1/2+3*x)*d := by unfold x; field_simp; ring
  have ht : tiltValue d t i = exp (66*t*x) := by
    unfold tiltValue x
    congr 1
    field_simp
    ring
  rw [ht]
  have hc : 0 ≤ (d.choose i:ℝ) := by positivity
  rcases le_total x 0 with hx | hx
  · have hh := ratio_iter (m:=d) (i:=i) (t:=t) (x:=0) le_rfl (by norm_num)
      (by linarith only [he,mul_nonpos_of_nonpos_of_nonneg hx hd.le])
    simp [stepRatio] at hh
    linarith only [mul_le_mul_of_nonneg_right h.qle hc,Nat.cast_le (α:=ℝ) |>.mpr hh,
      show 0 ≤ q^6/12*(d.choose i:ℝ)*exp (66*t*x) by positivity]
  rcases le_or_gt x (1/200) with hu | hu
  · have hh := ratio_iter hx hu (m:=d) (i:=i) (t:=t) he.le
    obtain ⟨hb,_,hl⟩ := ratio_bounds hx hu
    have h₁ : exp (-(13*t*x)) ≤ stepRatio x^t := by
      conv_rhs => rw [← exp_log (pow_pos hb t)]
      rw [log_pow,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) t)]
    have h₂ := exp_le_exp.mpr (show 5*(13*t*x) ≤ 66*t*x by
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hx])
    have h₃ : q ≤ stepRatio x^t + q^6/12*exp (66*t*x) :=
      (young h.qpos.le (13*t*x)).trans
        (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    linarith only [hh,mul_le_mul_of_nonneg_right h₃ hc]
  · linarith only [mul_le_mul_of_nonneg_right (large_point h hu) hc,
      Nat.cast_nonneg (α:=ℝ) (d.choose (i+t))]

theorem Tilt.moment (h : Tilt d p t q) :
    q^6/12 * avg (1/2) d (tiltValue d t) ≤ 2/3*p^2 := by
  have hd := h.dim
  let v : ℝ := 11*t/d
  have hh : avg (1/2) d (tiltValue d t) ≤ 1/p := by
    rw [show tiltValue d t = (fun i : ℕ => exp (v*(2*(i:ℝ)-((d:ℝ)-2*t)))) from rfl,mgf]
    have hb := pow_le_pow_left₀ (cosh_pos v).le (cosh_le_exp_half_sq v) d
    rw [← exp_nat_mul] at hb
    apply le_trans (mul_le_mul_of_nonneg_left hb (exp_pos _).le)
    rw [← exp_add,one_div,← exp_log h.positive,← exp_neg,exp_le_exp]
    have hlog := log_nonpos h.positive.le (by linarith only [h.half])
    unfold v
    field_simp
    linarith only [h.small,mul_nonpos_of_nonpos_of_nonneg hlog hd.le]
  have hp := h.positive
  have hx : q^2 ≤ 2*p := by
    linarith only [h.odds,mul_le_mul_of_nonneg_left h.half (sq_nonneg q)]
  have hx' := pow_le_pow_left₀ (sq_nonneg q) hx 3
  rw [← pow_mul,show (2:ℕ)*3=6 by rfl] at hx'
  refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  field_simp
  linarith only [hx']

end
end RM.Window

