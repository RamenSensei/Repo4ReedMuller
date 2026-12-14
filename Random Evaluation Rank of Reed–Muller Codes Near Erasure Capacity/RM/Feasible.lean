import RM.Overlap
import RM.SignedBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Numerical effects of a feasible power gap on the distance exponent and on
the redundancy rate after a degree increase. The proof shifts binomial atoms
in the upper tail itself, without reflecting the code.
-/
noncomputable section
namespace RM.Feasible
open Finset Real
open RM.Overlap hiding rate

def cut (z : ℝ) (i : ℕ) : ℝ := if z < (i:ℝ) then 1 else 0

def upper (m : ℕ) (z : ℝ) := avg (1/2) m (cut z)

theorem upper_eq (m r : ℕ) : upper m r = 1 - RM.rate m r := by
  have hc : cut r = (fun i => 1 - ball r i) := by
    funext i
    unfold cut ball
    by_cases h : i ≤ r
    · simp [show (i:ℤ) ≤ r by exact_mod_cast h, not_lt.mpr (show (i:ℝ) ≤ r by exact_mod_cast h)]
    · simp [show ¬ (i:ℤ) ≤ r by exact_mod_cast h, show (r:ℝ) < i by exact_mod_cast Nat.lt_of_not_ge h]
  rw [upper,hc,avg_sub,avg_const, RM.rate,← code_rate]
  rfl

theorem mgf (m : ℕ) (s z : ℝ) :
    avg (1/2) m (fun i => exp (s*(2*(i:ℝ)-z))) =
    exp (s*((m:ℝ)-z)) * (cosh s)^m := by
  induction m generalizing z with
  | zero => simp [avg]
  | succ m ih =>
    rw [avg, show shift (fun i => exp (s*(2*(i:ℝ)-z))) =
      (fun i : ℕ => exp (s*(2*(i:ℝ)-(z-2)))) by
        ext i; unfold shift; push_cast; ring_nf, ih, ih, pow_succ]
    push_cast
    let x := s*((m:ℝ)+1-z)
    rw [show s*((m:ℝ)-z)=x+(-s) by unfold x; ring,
        show s*((m:ℝ)-(z-2))=x+s by unfold x; ring,
        exp_add,exp_add]
    conv_rhs => rhs; rhs; rw [cosh_eq]
    unfold x
    ring

theorem tail (m : ℕ) {z x : ℝ} (hx : 0 ≤ x) (hz : (1/2+x)*m ≤ z) :
    upper m z ≤ exp (-2*x^2*m) := by
  let s := 2*x
  have hs : 0 ≤ s := by unfold s; positivity
  have h : upper m z ≤ avg (1/2) m (fun i => exp (s*(2*(i:ℝ)-2*z))) := by
    apply avg_mono (by norm_num) (by norm_num)
    intro i _
    unfold cut
    split
    next hi => exact Real.one_le_exp_iff.mpr (mul_nonneg hs (by linarith))
    next => exact (Real.exp_pos _).le
  rw [mgf] at h
  apply h.trans
  have hb := pow_le_pow_left₀ (Real.cosh_pos s).le (Real.cosh_le_exp_half_sq s) m
  rw [← Real.exp_nat_mul] at hb
  apply le_trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold s
  linarith only [mul_le_mul_of_nonneg_left hz hx]


theorem size (c : ℝ) (hc : 0 < c) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    exp (-2*(264/100000 : ℝ)^2*m) < (c/2)*(N m:ℝ)^(-(1/50000:ℝ)) := by
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (-log (c/2) * 100000000)
  refine ⟨m₀, fun m hm => ?_⟩
  have hn : -log (c/2) * 100000000 < m := hm₀.trans_le (by exact_mod_cast hm)
  have he : (N m:ℝ) = (2:ℝ)^m := by simp [N]
  rw [he, Real.rpow_def_of_pos (by positivity), Real.log_pow,
    ← Real.exp_log (by positivity : 0 < c/2), ← Real.exp_add, Real.exp_lt_exp]
  linarith only [hn, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) m), Nat.cast_nonneg (α:=ℝ) m]

theorem distance {m r : ℕ} (hr : r ≤ m)
    (h : exp (-2*(264/100000:ℝ)^2*m) < 1-RM.rate m r) :
    (N m:ℝ)^(49736/100000 : ℝ) ≤ (2:ℝ)^(m-r) := by
  have hh : (r:ℝ) < (1/2+(264/100000:ℝ))*m := by
    by_contra! hno
    have hu := tail m (by norm_num : (0:ℝ) ≤ 264/100000) hno
    rw [upper_eq] at hu
    exact h.not_ge hu
  rw [show (N m:ℝ) = (2:ℝ)^m by simp [N], ← Real.rpow_natCast_mul (by norm_num),
      ← Real.rpow_natCast, Nat.cast_sub hr]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem upper_sum (m : ℕ) (z : ℝ) :
    upper m z = (∑ i ∈ (range (m+1)).filter (fun j : ℕ => z < (j:ℝ)),
      (m.choose i:ℝ)) / 2^m := by
  have h := fair_powerset (univ : Finset (Fin m)) (cut z)
  rw [sum_powerset] at h
  simp only [sum_powersetCard _ _ (cut z), card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [upper,h,sum_filter]
  simp [cut,mul_ite]


def b : ℝ := 496956 / 503044
def ticks (m : ℕ) := 44*m/1000000

theorem ticks_le (m : ℕ) : (ticks m:ℝ) ≤ (44/1000000:ℝ)*m := by
  have h : ticks m * 1000000 ≤ 44*m := Nat.div_mul_le_self _ _
  have h' : (ticks m:ℝ) * 1000000 ≤ 44*m := by exact_mod_cast h
  linarith

theorem power_le (m : ℕ) :
    (N m:ℝ)^(-(8/10000000:ℝ)) ≤ b ^ ticks m := by
  have hpos : 0 < b := by unfold b; norm_num
  have hb : -(6088/496956:ℝ) ≤ Real.log b := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos hpos)
    unfold b
    norm_num
  rw [show (N m:ℝ) = (2:ℝ)^m by simp [N], Real.rpow_def_of_pos (by positivity),
    Real.log_pow, ← Real.exp_log (pow_pos hpos (ticks m)), Real.log_pow, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (ticks m)),
    ticks_le m, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m),
    Nat.cast_nonneg (α:=ℝ) m]

theorem atom_step {m i : ℕ} (hi : (i:ℝ)+1 ≤ (503044/1000000:ℝ)*m) :
    b * (m.choose i:ℝ) ≤ (m.choose (i+1):ℝ) := by
  have hle : i ≤ m := by
    have h : (i:ℝ) ≤ m := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    exact_mod_cast h
  have he : (m.choose (i+1):ℝ)*((i+1:ℕ):ℝ) = (m.choose i:ℝ)*((m-i:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m i
  rw [Nat.cast_sub hle,Nat.cast_succ] at he
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < i+1 by positivity)
  rw [he, mul_comm b, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold b
  linarith

theorem atom_shift {m i t : ℕ} (hi : (i:ℝ)+t ≤ (503044/1000000:ℝ)*m) :
    b^t * (m.choose i:ℝ) ≤ (m.choose (i+t):ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc]
    push_cast at hi
    have hb : 0 ≤ b := by unfold b; norm_num
    exact (mul_le_mul_of_nonneg_left (ih (by linarith)) hb).trans
      (atom_step (i:=i+t) (by push_cast; linarith))


/-- Retain all upper-tail indices at most 0.503 m. Their shifts are
distinct and all fall in the upper tail of the raised order. -/
theorem shifted_sum (m r : ℕ) :
    (upper m r - upper m (503/1000*m)) * b ^ ticks m ≤ upper m (r + ticks m : ℕ) := by
  let A (z : ℝ) := (range (m+1)).filter (fun j : ℕ => z < (j:ℝ))
  let S := A r \ A (503/1000*m)
  let f (i : ℕ) := (m.choose i:ℝ)
  let g (i : ℕ) := i + ticks m
  have hh (i : ℕ) (hi : i ∈ S) : (i:ℝ) + ticks m ≤ (503044/1000000:ℝ)*m := by
    obtain ⟨hl,hu⟩ := mem_sdiff.mp hi
    have hu' : (i:ℝ) ≤ 503/1000*m := le_of_not_gt (fun h => hu
      (mem_filter.mpr ⟨(mem_filter.mp hl).1,h⟩))
    linarith only [hu',ticks_le m]
  have sub : S.image g ⊆ A (r + ticks m : ℕ) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have h₁ := (mem_filter.mp (mem_sdiff.mp hi).1).2
    have h₂ : g i ≤ m := by
      have h : (g i:ℝ) ≤ m := by
        unfold g; push_cast
        linarith only [hh i hi,Nat.cast_nonneg (α:=ℝ) m]
      exact_mod_cast h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₂), by
      unfold g; push_cast; linarith only [h₁]⟩
  have hleft : (∑ i ∈ A r, f i) - (∑ i ∈ A (503/1000*m), f i) ≤ ∑ i ∈ S, f i := by
    rw [sub_le_iff_le_add, ← sum_union
        (show Disjoint S (A (503/1000*m)) from sdiff_disjoint)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => by
        by_cases h : i ∈ A (503/1000*m)
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
      (fun i _ _ => Nat.cast_nonneg _)
  have hright : (∑ i ∈ S, f i) * b ^ ticks m ≤ ∑ i ∈ A (r+ticks m:ℕ), f i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.cast_nonneg _))
    rw [sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h : Set.InjOn g ↑S),
        mul_comm, mul_sum]
    exact sum_le_sum (fun i hi => atom_shift (hh i hi))
  rw [upper_sum,upper_sum,upper_sum,← sub_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hleft (pow_nonneg (by unfold b; norm_num) _)).trans hright)
    (by positivity)


theorem raised {m r : ℕ} (h : exp (-2*(264/100000:ℝ)^2*m) < (1-RM.rate m r)/2) :
    (1-RM.rate m r)/2 * (N m:ℝ)^(-(8/10000000:ℝ)) ≤
      1-RM.rate m (r+44*m/1000000) := by
  have ht := tail m (by norm_num : (0:ℝ) ≤ 3/1000)
    (show (1/2+(3/1000:ℝ))*m ≤ 503/1000*m by linarith)
  have he : exp (-2*(3/1000:ℝ)^2*m) ≤ exp (-2*(264/100000:ℝ)^2*m) := by
    rw [exp_le_exp]
    linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have hw := shifted_sum m r
  rw [upper_eq,upper_eq] at hw
  refine le_trans ?_ hw
  have ha : 0 ≤ (1-RM.rate m r)/2 := ((exp_pos _).trans h).le
  exact mul_le_mul (by linarith only [ht,he,h]) (power_le m) (by positivity)
    (by linarith only [ht,he,h,ha])

theorem feasible (c : ℝ) (hc : 0 < c) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m,
    c * (N m:ℝ)^(-(1/50000:ℝ)) ≤ 1 - RM.rate m r →
    (N m:ℝ)^(49736/100000:ℝ) ≤ (2:ℝ)^(m-r) ∧
    (1-RM.rate m r)/2 * (N m:ℝ)^(-(8/10000000:ℝ)) ≤
      1-RM.rate m (r+44*m/1000000) := by
  obtain ⟨m₀,hm₀⟩ := size c hc
  refine ⟨m₀,fun m hm r hr h => ?_⟩
  have he : exp (-2*(264/100000:ℝ)^2*m) < (1-RM.rate m r)/2 := by
    linarith only [hm₀ m hm,h]
  exact ⟨distance hr (by linarith only [he, Real.exp_pos (-2*(264/100000:ℝ)^2*m)]), raised he⟩

end RM.Feasible

