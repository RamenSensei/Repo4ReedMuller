import RM.Feasible
import RM.Discard

/-!
A short order increase on the full cube. The dimension parameter is m,
and a lower bound a for a tail fixes the order shift. The cutoff used to
compare individual binomial atoms is 5/2 standard square-root scales
above the center. This argument uses a weaker exponent than the general
filtered-product estimate.
-/
namespace RM.Transitive
open Finset Real Feasible Iso
noncomputable section

def minTail (m : ℕ) := exp (-(m:ℝ)/40000)

def stepRatio (x : ℝ) := (1-6*x)/(1+6*x)

theorem ratio_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/200) :
    0 < stepRatio x ∧ stepRatio x ≤ 1 ∧ -13*x ≤ log (stepRatio x) := by
  have hh : 0 < 1-6*x := by linarith only [hx']
  have hb : 0 < stepRatio x := div_pos hh (by positivity)
  refine ⟨hb, (div_le_iff₀ (by positivity : 0 < 1+6*x)).mpr (by linarith only [hx]),
    le_trans ?_ (one_sub_inv_le_log_of_pos hb)⟩
  rw [stepRatio, inv_div, le_sub_comm, div_le_iff₀ hh]
  linarith only [mul_le_mul_of_nonneg_right hx' hx, hx]

private theorem ratio_step {m i : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/200)
    (hi : (i:ℝ)+1 ≤ (1/2+3*x)*m) :
    stepRatio x * (m.choose i:ℝ) ≤ (m.choose (i+1):ℝ) := by
  have hle : i ≤ m := by
    have h : (i:ℝ) ≤ m := by
      linarith only [hi,mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg (α:=ℝ) m),
        Nat.cast_nonneg (α:=ℝ) m]
    exact_mod_cast h
  have he : (m.choose (i+1):ℝ)*((i+1:ℕ):ℝ) = (m.choose i:ℝ)*((m-i:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m i
  rw [Nat.cast_sub hle,Nat.cast_succ] at he
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < i+1 by positivity)
  rw [he, mul_comm (stepRatio x), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [stepRatio, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hi,hx]

theorem ratio_iter {m i t : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/200)
    (hi : (i:ℝ)+t ≤ (1/2+3*x)*m) :
    stepRatio x ^ t * (m.choose i:ℝ) ≤ (m.choose (i+t):ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc]
    push_cast at hi
    have hb := (ratio_bounds hx hx').1
    exact (mul_le_mul_of_nonneg_left (ih (by linarith only [hi])) hb.le).trans
      (ratio_step (i:=i+t) hx hx' (by push_cast; linarith only [hi]))

theorem shift_sum (m r t : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/200)
    (ht : z+t ≤ (1/2+3*x)*m) :
    (upper m r - upper m z) * stepRatio x ^ t ≤ upper m (r + t : ℕ) := by
  let A (y : ℝ) := (range (m+1)).filter (fun j : ℕ => y < (j:ℝ))
  let S := A r \ A z
  let f (i : ℕ) := (m.choose i:ℝ)
  let g (i : ℕ) := i + t
  have hh (i : ℕ) (hi : i ∈ S) : (i:ℝ) + t ≤ (1/2+3*x)*m := by
    obtain ⟨hl,hu⟩ := mem_sdiff.mp hi
    have hu' : (i:ℝ) ≤ z := le_of_not_gt (fun h => hu (mem_filter.mpr ⟨(mem_filter.mp hl).1,h⟩))
    linarith only [hu',ht]
  have sub : S.image g ⊆ A (r + t : ℕ) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have h₁ := (mem_filter.mp (mem_sdiff.mp hi).1).2
    have h₂ : g i ≤ m := by
      have h : (g i:ℝ) ≤ m := by
        unfold g
        push_cast
        linarith only [hh i hi,mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg (α:=ℝ) m),
          Nat.cast_nonneg (α:=ℝ) m]
      exact_mod_cast h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₂), by
      unfold g; push_cast; linarith only [h₁]⟩
  have hleft : (∑ i ∈ A r, f i) - (∑ i ∈ A z, f i) ≤ ∑ i ∈ S, f i := by
    rw [sub_le_iff_le_add, ← sum_union (show Disjoint S (A z) from sdiff_disjoint)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => by
        by_cases h : i ∈ A z
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
      (fun i _ _ => Nat.cast_nonneg _)
  have hright : (∑ i ∈ S, f i) * stepRatio x ^ t ≤ ∑ i ∈ A (r+t:ℕ), f i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.cast_nonneg _))
    rw [sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h : Set.InjOn g ↑S),
        mul_comm, mul_sum]
    exact sum_le_sum (fun i hi => ratio_iter hx hx' (hh i hi))
  rw [upper_sum,upper_sum,upper_sum,← sub_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hleft (pow_nonneg (ratio_bounds hx hx').1.le _)).trans hright)
    (by positivity)

private theorem shifted_bound {m t : ℕ} {x a : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/200)
    (ha : 0 < a) (ha' : a ≤ 1/2) (he : x^2 * m = -log a)
    (ht : (t:ℝ) ≤ x*m/50) (r : ℕ) :
    (1 - rate m r - a/100) * stepRatio x ^ t ≤ 1 - rate m (r+t) := by
  have ht' := tail m (show 0 ≤ 5/2*x by positivity) le_rfl
  have hu : upper m ((1/2+5/2*x)*m) ≤ a/100 := by
    apply le_trans ht'
    have h0 := Real.log_nonpos ha.le (show a ≤ 1 by linarith only [ha'])
    have h₁ : exp (-2*(5/2*x)^2*m) ≤ exp (↑(8:ℕ) * log a) := by
      rw [exp_le_exp]
      push_cast
      linarith only [he,h0]
    rw [exp_nat_mul,exp_log ha] at h₁
    have h₂ := pow_le_pow_left₀ ha.le ha' 7
    rw [pow_succ a 7] at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ ha.le,ha]
  have hw := shift_sum m r t (z:=(1/2+5/2*x)*m) hx hx'
    (by linarith only [ht,mul_nonneg hx (Nat.cast_nonneg (α:=ℝ) m)])
  rw [upper_eq,upper_eq] at hw
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hu _)
    (pow_nonneg (ratio_bounds hx hx').1.le _)) hw

private theorem ratio_square {m t : ℕ} {x a : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/200)
    (ha : 0 < a) (hlog : log a ≤ -1/2) (he : x^2 * m = -log a)
    (ht : (t:ℝ) ≤ x*m/50) :
    6/5 * a ≤ (stepRatio x ^ t)^2 := by
  obtain ⟨hb,_,hl⟩ := ratio_bounds hx hx'
  have hu : 6/5 ≤ exp (-(2/5)*log a) := by
    linarith only [Real.add_one_le_exp (-(2/5)*log a),hlog]
  refine (mul_le_mul_of_nonneg_right hu ha.le).trans ?_
  conv_lhs => rhs; rw [← exp_log ha]
  rw [← exp_add, ← exp_log (pow_pos (pow_pos hb t) 2), log_pow, log_pow, exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_right ht hx,he,hlog]

private theorem discard_small {m t : ℕ} (hm : 5*10^23 ≤ m) {x a : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/200) (ha : 0 < a) (hlog : log a ≤ -1/2)
    (he : x^2 * m = -log a) (ht : x*m/50 ≤ (t:ℝ)+1) :
    discardShift m t ≤ a/10000000 := by
  have hm' : 5*(10:ℝ)^23 ≤ m := by exact_mod_cast hm
  let D := x*m
  have hD : 0 ≤ D := by unfold D; positivity
  have hd : (m:ℝ)/2 ≤ D^2 := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_right (show 1/2 ≤ x^2*m by
      linarith only [he,hlog]) (Nat.cast_nonneg (α:=ℝ) m)]
  have hd' : 10000 ≤ D := by
    by_contra! hno
    linarith only [hd,hm',pow_le_pow_left₀ hD hno.le 2]
  have hpoly : 128 * (m:ℝ) * 10000000 ≤ exp (↑(4:ℕ)*(D/3000)) := by
    rw [exp_nat_mul]
    have hu : D/3000 ≤ exp (D/3000) := by linarith only [add_one_le_exp (D/3000)]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hu 4)
    linarith only [pow_le_pow_left₀ (by positivity) hd 2,
      mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α:=ℝ) m),
      Nat.cast_nonneg (α:=ℝ) m]
  rw [shift_eq, le_div_iff₀ (by norm_num), mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right hpoly (by positivity))
  rw [Real.rpow_def_of_pos (by norm_num), ← exp_add, ← exp_log ha, exp_le_exp]
  push_cast
  have hL : D/200 ≥ -log a := by
    unfold D
    linarith only [he, mul_le_mul_of_nonneg_right hx' (mul_nonneg hx (Nat.cast_nonneg (α:=ℝ) m))]
  change D/50 ≤ (t:ℝ)+1 at ht
  linarith only [ht,hL,hd',
    mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) t)]

/-- A common shift and a multiplicative retention bound for all orders. -/
structure Window (m : ℕ) (a : ℝ) (t : ℕ) (B : ℝ) : Prop where
  positive : 0 < B
  bounded : B ≤ 1
  square : 6/5*a ≤ B^2
  shifted : ∀ r, (1 - rate m r - a/100) * B ≤ 1 - rate m (r+t)
  small : discardShift m t ≤ a/10000000
  logs : log (1/(a/100)) ≤ m

theorem window {m : ℕ} (hm : 5*10^23 ≤ m) {a : ℝ} (ha : minTail m ≤ a)
    (ha' : a ≤ 1/2) : ∃ t B, Window m a t B := by
  have hm' : 5*(10:ℝ)^23 ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith only [hm']
  have ha0 : 0 < a := (exp_pos _).trans_le ha
  have hlog : log a ≤ -1/2 := by
    have h := log_le_log ha0 ha'
    rw [one_div,log_inv] at h
    linarith only [h, Real.log_two_gt_d9.le]
  have hlow : -(m:ℝ)/40000 ≤ log a := by
    have h := log_le_log (exp_pos _) ha
    rwa [log_exp] at h
  let x := √(-log a / m)
  have hx : 0 ≤ x := sqrt_nonneg _
  have hx' : x ≤ 1/200 := by
    refine sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ hm0).mpr ?_⟩
    linarith only [hlow]
  have he : x^2*m = -log a := by
    unfold x
    rw [sq_sqrt (div_nonneg (by linarith only [hlog]) hm0.le), div_mul_cancel₀ _ hm0.ne']
  let t := ⌊x*m/50⌋₊
  have ht : (t:ℝ) ≤ x*m/50 := Nat.floor_le (by positivity)
  have ht' : x*m/50 ≤ (t:ℝ)+1 := (Nat.lt_floor_add_one _).le
  obtain ⟨hb,hb',_⟩ := ratio_bounds hx hx'
  refine ⟨t,stepRatio x^t, pow_pos hb _, pow_le_one₀ hb.le hb' ,
    ratio_square hx hx' ha0 hlog he ht,shifted_bound hx hx' ha0 ha' he ht,
    discard_small hm hx hx' ha0 hlog he ht', ?_⟩
  rw [one_div, log_inv, log_div ha0.ne' (by norm_num)]
  linarith only [hlow,hm',log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]

end
end RM.Transitive
