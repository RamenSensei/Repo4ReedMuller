import RM.CutScale
import RM.Margin
import RM.Small

/-! Discharge the numerical deletion budget in the central band. -/
namespace RM.History
open Finset Real Cut
noncomputable section

namespace Contact

variable {m r : ℕ}

def cutFraction (m r : ℕ) := (2:ℝ)^(-(85/100:ℝ)*A m r)

theorem depth_A (hm : 10^24 ≤ m) (h : centralCut m ≤ balance m r) :
    depth m r ≤ A m r / 100 := by
  have hb := scale_of_central h
  have h₀ := (depth_bounds hb).1
  unfold A
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<100)]
  apply le_min
  · have hh : 2700 * depth m r ≤ W m r := by
      apply Real.le_sqrt_of_sq_le
      linarith only [mul_le_mul_of_nonneg_right (depth_central h) h₀,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h₀]
    linarith only [hh,h₀]
  · linarith only [(label_bounds (by omega) hb).1,depth_central h,Nat.cast_nonneg (α:=ℝ) m]

theorem cut_exp (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    1000000 * (m:ℝ) ≤ (2:ℝ)^((14/100:ℝ)*A m r) := by
  let x := √(m:ℝ)/2000
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  have h₁ : 1000000 * (m:ℝ) ≤ x^4 := by
    unfold x
    rw [div_pow,show (4:ℕ) = 2*2 by norm_num,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α:=ℝ) m),
      Nat.cast_nonneg (α:=ℝ) m]
  have hx : 0 ≤ x := by unfold x; positivity
  have h₂ : x^4 ≤ (exp x)^4 := by
    exact pow_le_pow_left₀ hx (by linarith only [Real.add_one_le_exp x]) _
  apply h₁.trans (h₂.trans _)
  rw [← Real.exp_nat_mul,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp]
  have ha := A_lower hm hb
  have ha' : 0 ≤ A m r := by linarith only [ha,Real.sqrt_nonneg (m:ℝ)]
  unfold x
  norm_num
  linarith only [ha,Real.sqrt_nonneg (m:ℝ),mul_le_mul_of_nonneg_right log_two_gt_d9.le ha']

theorem cut_sparse (hm : 10^24 ≤ m) (h : centralCut m ≤ balance m r) :
    (horizon m r:ℝ) ≤ Cut.budget m r * (cutFraction m r * M m r) := by
  have hb := scale_of_central h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : (2:ℝ)^(-A m r) ≤ Cut.budget m r * cutFraction m r := by
    rw [Cut.budget,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left (cut_exp hm hb) (by positivity))
    rw [balance_rpow hb,cutFraction,← Real.rpow_add (by norm_num : (0:ℝ)<2),
      ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [depth_A hm h])
  have hh : (horizon m r:ℝ) ≤ M m r * (2:ℝ)^(-A m r) :=
    Nat.floor_le (mul_nonneg (M_pos _ _).le (by positivity))
  rw [← mul_assoc,mul_comm _ (M m r)]
  exact hh.trans (mul_le_mul_of_nonneg_left he (M_pos _ _).le)

theorem cutFraction_range (hm : 10^24 ≤ m) (h : centralCut m ≤ balance m r) :
    cutFraction m r ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold cutFraction; positivity,
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by linarith only [A_large hm (scale_of_central h)])⟩

end Contact

open Contact

variable {m r : ℕ}

/-- Secure prefixes already control the label code on all deleted
labels. Monotonicity then controls either choice of the punctures. -/
theorem Plan.Secure.cut_input {a : Plan m r} {i : ℕ} (h : a.Secure i) (hi : i ≤ a.h)
    (hm : 10^24 ≤ m) (hr : r < m) (hc : centralCut m ≤ balance m r) :
    a.CutInput i (Guard.level m r) (cutFraction m r) := by
  have hh : (i:ℝ) ≤ Cut.budget m r * (cutFraction m r * M m r) := by
    refine le_trans ?_ (cut_sparse hm hc)
    exact_mod_cast hi.trans_eq a.h_eq
  refine ⟨cutFraction_range hm hc,hh,?_,?_⟩
  · intro d Z _ hz
    have hu : Z ∪ a.removed i d ⊆ a.past i ∪ Z := by
      rw [union_comm]
      exact union_subset_union (image_mono _ (filter_subset _ _)) (Subset.refl _)
    have he := h Z hz
    apply (Nat.cast_le.mpr (Guard.mono (Guard.level m r) hu)).trans
    exact he.trans_eq (by ring)
  · intro d
    have ho : cutOrder m r d = r ∨ cutOrder m r d = m-1-r := by
      cases d
      · exact Or.inl rfl
      · exact Or.inr rfl
    have he := (Margin.binomial hm hc (scale_of_central hc) ho hr
      (Nat.lt_succ_self (Guard.level m r))).2
    linarith only [he]

/-- At these parameters the small-support estimate supplies the
deterministic guard used by the deletion algorithm. -/
theorem central_guard (hm : 10^24 ≤ m) (hc : centralCut m ≤ balance m r) :
    Guard.Sparse (labelBits m r) (Guard.level m r) (balance m r / 5000)
      (Guard.cutoffSize m r) := by
  intro Z hz
  have hz' : (Z.card:ℝ) ≤ 4 * (2:ℝ)^(-(85/100:ℝ)*A m r) * M m r := by
    rw [mul_assoc]
    exact hz
  apply (small hm hc Z hz').trans_eq
  ring

end
end RM.History
