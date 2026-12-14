import RM.ContactNumeric

/-! Scale of the horizon and existence of a starting deletion plan. -/
namespace RM.History
open Finset Real
noncomputable section

namespace Contact
def W (m r : ℕ) := √((m:ℝ) * depth m r)
def A (m r : ℕ) := min (39/1000 * W m r) (8/10 * labelBits m r)
def D (m r i : ℕ) := Real.log (M m r / (i:ℝ)) / Real.log 2
def δ (m r : ℕ) := (labelBits m r:ℝ) / m

variable {m r : ℕ}

theorem M_pos (m r : ℕ) : 0 < M m r := by unfold M; positivity

theorem M_eq (m r : ℕ) : M m r = (N (labelBits m r):ℝ) := by simp [M,N]

theorem δ_bounds (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    27/1000000 ≤ δ m r ∧ δ m r ≤ 133/1000000 := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [δ,le_div_iff₀ hp,div_le_iff₀ hp]
  exact label_bounds (by omega) hb

theorem W_lower (hb : scale m ≤ balance m r) : √(m:ℝ) ≤ W m r :=
  Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg _) (depth_one hb))

theorem A_lower (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    39/1000 * √(m:ℝ) ≤ A m r := by
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  have hs : (10:ℝ)^12 ≤ √(m:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [hm'])
  have ht := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (m:ℝ))
  rw [← sq,Real.sq_sqrt (Nat.cast_nonneg _)] at ht
  apply le_min (mul_le_mul_of_nonneg_left (W_lower hb) (by norm_num))
  linarith only [ht,(label_bounds (by omega) hb).1,hs]

theorem A_large (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    (10:ℝ)^10 ≤ A m r := by
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  have hs : (10:ℝ)^12 ≤ √(m:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [hm'])
  linarith only [hs,A_lower hm hb]

theorem A_le (m r : ℕ) : A m r ≤ 8/10 * labelBits m r := min_le_right _ _

theorem A_le_W (m r : ℕ) : A m r ≤ 39/1000 * W m r := min_le_left _ _

theorem horizon_bounds (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    0 < horizon m r ∧ (horizon m r:ℝ) ≤ M m r / 2 := by
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  have hd : 1 ≤ M m r * (2:ℝ)^(-A m r) := by
    rw [M,← Real.rpow_natCast,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.one_le_rpow (by norm_num)
    linarith only [A_le m r,Nat.cast_nonneg (α:=ℝ) (labelBits m r)]
  change 0 < ⌊M m r * (2:ℝ)^(-A m r)⌋₊ ∧ (⌊M m r * (2:ℝ)^(-A m r)⌋₊:ℝ) ≤ _
  refine ⟨Nat.le_floor (by simpa only [Nat.cast_one] using hd),?_⟩
  apply le_trans (Nat.floor_le (zero_le_one.trans hd))
  rw [div_eq_mul_one_div, show (1/2:ℝ) = (2:ℝ)^(-(1:ℝ)) by norm_num]
  apply mul_le_mul_of_nonneg_left _ (M_pos _ _).le
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [A_large hm hb])

theorem D_pow (m r i : ℕ) (hi : 0 < i) :
    (2:ℝ)^(-D m r i) = (i:ℝ)/M m r := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    D,mul_div_cancel₀ _ hl.ne',Real.exp_log (div_pos (M_pos _ _) (by positivity)),inv_div]

theorem D_anti {i j : ℕ} (hi : 0 < i) (h : i ≤ j) :
    D m r j ≤ D m r i := by
  have hj : (0:ℝ) < j := by exact_mod_cast hi.trans_le h
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  exact Real.log_le_log (div_pos (M_pos _ _) hj)
    (div_le_div_of_nonneg_left (M_pos _ _).le (by positivity) (by exact_mod_cast h))

theorem D_upper (m r i : ℕ) (hi : 0 < i) : D m r i ≤ labelBits m r := by
  apply le_trans (D_anti (m:=m) (r:=r) (i:=1) Nat.one_pos hi)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [D,Nat.cast_one,div_one,M,Real.log_pow,mul_div_cancel_right₀ _ hl.ne']

theorem D_lower (m r i : ℕ) (hi : 0 < i) (hh : i ≤ horizon m r) :
    A m r ≤ D m r i := by
  have hhi : (i:ℝ) ≤ M m r * (2:ℝ)^(-A m r) := (Nat.cast_le.mpr hh).trans
    (Nat.floor_le (mul_nonneg (M_pos _ _).le (by positivity)))
  have hh' : (2:ℝ)^(-D m r i) ≤ (2:ℝ)^(-A m r) := by
    rw [D_pow m r i hi,div_le_iff₀ (M_pos _ _),mul_comm]
    exact hhi
  exact neg_le_neg_iff.mp ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp hh')

theorem D_terminal (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    D m r (horizon m r) ≤ A m r + 1 := by
  let i := horizon m r
  have hp : 0 < i := (horizon_bounds hm hb).1
  have hh : M m r * (2:ℝ)^(-A m r) < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hh' : (2:ℝ)^(-(A m r + 1)) ≤ (2:ℝ)^(-D m r i) := by
    rw [D_pow m r i hp,le_div_iff₀ (M_pos _ _),neg_add,Real.rpow_add (by norm_num : (0:ℝ)<2),
      show (2:ℝ)^(-(1:ℝ)) = 1/2 by norm_num]
    linarith only [hh,show (1:ℝ) ≤ i by exact_mod_cast hp]
  exact neg_le_neg_iff.mp ((Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp hh')

end Contact


open Contact

theorem start_plan {m r : ℕ} (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    Nonempty (Plan m r) := by
  have hbits : labelBits m r ≤ m := by
    have hh := (label_bounds (by omega) hb).2
    exact_mod_cast (show (labelBits m r:ℝ) ≤ m by
      linarith only [hh,Nat.cast_nonneg (α:=ℝ) m])
  obtain ⟨hp,hl⟩ := horizon_bounds hm hb
  have hh : horizon m r ≤ N (labelBits m r) := by
    have he := M_eq m r
    exact_mod_cast (show (horizon m r:ℝ) ≤ N (labelBits m r) by
      linarith only [hl,he,M_pos m r])
  let e := (Fintype.equivFinOfCardEq (card_point (labelBits m r))).symm
  let target (i : ℕ) : Point m := if hi : i < N (labelBits m r) then
    (e ⟨i,hi⟩).image (Fin.castLE hbits) else ∅
  refine ⟨⟨horizon m r,rfl,hp,hl,hbits,target,fun _ => false,?_,?_⟩⟩
  · intro i hi
    have hh' := hi.trans_le hh
    unfold target
    rw [dif_pos hh']
    apply filter_true_of_mem
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact k.isLt
  · intro i hi j hj he
    unfold target at he
    rw [dif_pos (lt_of_lt_of_le hi hh),dif_pos (lt_of_lt_of_le hj hh)] at he
    exact congrArg Fin.val (e.injective (image_injective (Fin.castLE_injective hbits) he))

end
end RM.History
