import RM.ContactBinomial

/-! Uniform numerical estimates for a label order and a free-coordinate order. -/
namespace RM.History.Contact
open Real Feasible
noncomputable section

/-- The order used to test the growth of the label code. It may exceed b. -/
def cutoff (b : ℕ) (x : ℝ) : ℕ := ⌈(b:ℝ)/2 + √(b*(x+3))⌉₊

def floorRate (m b : ℕ) (l x : ℝ) : ℝ :=
  (2:ℝ)^(-(224:ℝ) - 3/2*l - 220*(b/m:ℝ)*x)

def shiftSize (m b d : ℕ) (l x : ℝ) : ℕ :=
  ⌈√((35/100:ℝ)*m*l) + √(b*(x+3)) + √(d:ℝ) + 1⌉₊

variable {m b d : ℕ} {l x : ℝ}

theorem cutoff_tail (hb : 0 < (b:ℝ)) (hx : 1 ≤ x) :
    1 - RM.rate b (cutoff b x) ≤ (2:ℝ)^(-x)/8 := by
  let z := √(b*(x+3))
  have hz : z^2 = b*(x+3) := Real.sq_sqrt (mul_nonneg hb.le (by linarith))
  have hh : (1/2+z/b)*(b:ℝ) ≤ cutoff b x := by
    rw [add_mul,div_mul_cancel₀ _ hb.ne',one_div,inv_mul_eq_div]
    exact Nat.le_ceil _
  rw [← upper_eq]
  apply le_trans (Feasible.tail b (show 0 ≤ z/b by unfold z; positivity) hh)
  rw [show -2*(z/b)^2*(b:ℝ) = -2*(x+3) by rw [div_pow,hz]; field_simp,
    show (8:ℝ)=(2:ℝ)^(3:ℝ) by norm_num,
    ← Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.exp_le_exp]
  have hu := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (show 0 ≤ x+3 by linarith)
  linarith only [hu,hx]

structure Sizes (m b d : ℕ) (l x : ℝ) : Prop where
  size : (10:ℝ)^24 ≤ m
  len : d+b = m
  label : (b:ℝ) ≤ 133/1000000*m
  lower : 1 ≤ l
  upper : l ≤ 21/1000000*m
  xlo : 1 ≤ x
  xhi : x ≤ b

theorem Sizes.free (h : Sizes m b d l x) : (999/1000:ℝ)*m ≤ d := by
  have he : (d:ℝ)+b = m := by exact_mod_cast h.len
  linarith only [he,h.label,h.size]

theorem Sizes.pos (h : Sizes m b d l x) : 0 < (d:ℝ) := by
  linarith only [h.size,h.free]

theorem Sizes.shift_sq (h : Sizes m b d l x) :
    ((shiftSize m b d l x:ℝ)+1)^2 ≤ 41/100*m*l + 64*b*x + 64*d := by
  let u := √((35/100:ℝ)*m*l)
  let v := √(b*(x+3))
  let s := √(d:ℝ)
  have hl : 0 ≤ l := by linarith only [h.lower]
  have hx : 0 ≤ x := by linarith only [h.xlo]
  have hu : u^2 = (35/100:ℝ)*m*l := Real.sq_sqrt (by positivity)
  have hv : v^2 = b*(x+3) := Real.sq_sqrt (by positivity)
  have hs : s^2 = d := Real.sq_sqrt (by positivity)
  have hs' : 3 ≤ s := by
    have hh : 9 ≤ (d:ℝ) := by linarith only [h.size,h.free]
    nlinarith only [hh,hs,show 0 ≤ s by unfold s; positivity]
  have ht : (shiftSize m b d l x:ℝ)+1 ≤ u+v+s+3 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ u+v+s+1 by unfold u v s; positivity)
    change (⌈u+v+s+1⌉₊:ℝ)+1 ≤ _
    linarith only [hh]
  have hv' : v^2 ≤ 4*b*x := by
    linarith only [hv,mul_le_mul_of_nonneg_left h.xlo (Nat.cast_nonneg (α:=ℝ) b)]
  have hs'' : (s+3)^2 ≤ 4*d := by
    nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ 3*s+3 by linarith)]
  have hp := sq_nonneg (3*u-20*(v+(s+3)))
  have hq := sq_nonneg (v-(s+3))
  apply le_trans (pow_le_pow_left₀ (by positivity) ht 2)
  linarith only [hp,hq,hu,hv',hs'',sq_nonneg u,sq_nonneg (v+(s+3))]


theorem Sizes.shift_small (h : Sizes m b d l x) : (shiftSize m b d l x:ℝ) ≤ d/40 := by
  have hm : 0 ≤ (m:ℝ) := by positivity
  have hb : 0 ≤ (b:ℝ) := by positivity
  have h₀ : (d:ℝ) ≤ m := by exact_mod_cast (show d ≤ m by have := h.len; omega)
  have hc : ((shiftSize m b d l x:ℝ)+1)^2 ≤ ((d:ℝ)/40)^2 := by
    have hu := mul_le_mul_of_nonneg_left h.upper hm
    have hv := mul_le_mul_of_nonneg_left h.xhi hb
    have hw := pow_le_pow_left₀ (by positivity) h.label 2
    have hf := pow_le_pow_left₀ (by positivity) h.free 2
    linarith only [h.shift_sq,hu,hv,hw,hf,h₀,mul_le_mul_of_nonneg_right h.size hm,hm]
  nlinarith only [hc, Nat.cast_nonneg (α:=ℝ) (shiftSize m b d l x),h.pos]

theorem Sizes.exponent (h : Sizes m b d l x) :
    let t := (shiftSize m b d l x:ℝ)
    (17/8)*t*(t+1)/d ≤ log 2 * (222 + 3/2*l + 220*(b/m:ℝ)*x) := by
  let t := (shiftSize m b d l x:ℝ)
  have hm : 0 < (m:ℝ) := by linarith only [h.size]
  have hl : 0 ≤ l := by linarith only [h.lower]
  have hx : 0 ≤ x := by linarith only [h.xlo]
  have hl' := mul_le_mul_of_nonneg_right h.free hl
  have hq : (999/1000:ℝ)*b*x ≤ (b/m:ℝ)*x*d := by
    have hh := mul_le_mul_of_nonneg_left h.free
      (show 0 ≤ (b/m:ℝ)*x by positivity)
    rw [show (b/m:ℝ)*x*(999/1000*m) = 999/1000*b*x by field_simp] at hh
    exact hh
  have hu : (69/100:ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (by positivity))
  rw [div_le_iff₀ h.pos]
  have ht : (17/8)*t*(t+1) ≤ 17/8*(t+1)^2 := by
    linarith only [show 0 ≤ t by unfold t; positivity]
  refine ht.trans ?_
  unfold t
  linarith only [hl',hq,h.shift_sq,mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) hx,
    mul_nonneg hm.le hl,h.pos]

theorem Sizes.free_rate (h : Sizes m b d l x) {u : ℕ}
    (hu : (m:ℝ)/2 - √((35/100:ℝ)*m*l) ≤ u) :
    floorRate m b l x ≤ Overlap.rate d ((u:ℤ)-cutoff b x) := by
  let t := shiftSize m b d l x
  have hd : (d:ℝ)+b = m := by exact_mod_cast h.len
  have hj : (cutoff b x:ℝ) < (b:ℝ)/2 + √(b*(x+3)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have ht : √((35/100:ℝ)*m*l) + √(b*(x+3)) + √(d:ℝ) + 1 ≤ t := Nat.le_ceil _
  have hz : (d:ℝ) - (((u:ℤ)-cutoff b x:ℤ):ℝ) - 1 ≤ (d:ℝ)/2-√(d:ℝ)+t := by
    push_cast
    linarith only [hd,hj,ht,hu]
  rw [rate_upper]
  apply le_trans _ (shift_lower d t h.pos h.shift_small hz)
  rw [floorRate, show (1/4:ℝ) = (2:ℝ)^(-(2:ℝ)) by norm_num,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    ← Real.exp_add,Real.exp_le_exp]
  unfold t
  have hh := h.exponent
  dsimp only at hh
  rw [neg_mul,neg_mul,neg_div]
  linarith only [hh]


theorem balance_rpow {r : ℕ} (h : scale m ≤ balance m r) :
    balance m r = (2:ℝ)^(-depth m r) := by
  have hp : 0 < balance m r := (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),depth,← neg_div,neg_neg,
    mul_div_cancel₀ _ hl.ne',Real.exp_log hp]

theorem order_lower {r u : ℕ} (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r)
    (hu : balance m r ≤ RM.rate m u) :
    (m:ℝ)/2 - √((35/100:ℝ)*m*depth m r) ≤ u := by
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith only [hm']
  have hl := depth_one hb
  let l := depth m r
  have hl' : 0 < l := by unfold l; linarith only [hl]
  let z := √((347/1000:ℝ)*m*l)
  have hz : z^2 = (347/1000:ℝ)*m*l := Real.sq_sqrt (by positivity)
  have hgap : z + 1 ≤ √((35/100:ℝ)*m*l) := by
    apply Real.le_sqrt_of_sq_le
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ l from hl) hp.le
    linarith only [hh,hz,hm',sq_nonneg (z-1000)]
  have he : Real.exp (-2*(z/m)^2*m) < balance m r := by
    rw [balance_rpow hb, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      Real.exp_lt_exp, show -2*(z/m)^2*m = -694/1000*l by rw [div_pow,hz]; field_simp; ring]
    change -(694:ℝ)/1000*l < Real.log 2 * -l
    linarith only [mul_lt_mul_of_pos_right Real.log_two_lt_d9 hl',hl']
  by_contra! hno
  have hh : (1/2+z/m)*(m:ℝ) ≤ m-(u:ℝ)-1 := by
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    unfold l at hgap
    linarith only [hgap,hno]
  have hr := Feasible.tail m (show 0 ≤ z/m by unfold z; positivity) hh
  have hru : RM.rate m u = upper m (m-(u:ℝ)-1) := by
    change (K m u:ℝ) / N m = _
    rw [← Overlap.code_rate,rate_upper]
    push_cast
    rfl
  rw [hru] at hu
  exact he.not_ge (hu.trans hr)

theorem free_rate {r u : ℕ} (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r)
    (hu : balance m r ≤ RM.rate m u)
    (hlo : 1 ≤ x) (hhi : x ≤ labelBits m r) :
    floorRate m (labelBits m r) (depth m r) x ≤
      Overlap.rate (freeBits m r) ((u:ℤ)-cutoff (labelBits m r) x) := by
  have hh := (label_bounds (by omega) hb).2
  have he : labelBits m r ≤ m := by
    exact_mod_cast (show (labelBits m r:ℝ) ≤ m by
      linarith only [hh,Nat.cast_nonneg (α:=ℝ) m])
  have hs : Sizes m (labelBits m r) (freeBits m r) (depth m r) x :=
    ⟨by exact_mod_cast hm,Nat.sub_add_cancel he,hh,depth_one hb,(depth_bounds hb).2,hlo,hhi⟩
  exact hs.free_rate (order_lower hm hb hu)

end
end RM.History.Contact
