import RM.Contract
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Maskwise duality reduces the critical mean estimate
to rates at most one half. No symmetry of the failure probability is assumed. -/
namespace RM
open Finset Module Pivotal
noncomputable section
variable {m r : ℕ}

private def pairing (O : Finset (Point m)) : (↥O → Bit) →ₗ[Bit] Dual Bit (↥O → Bit) where
  toFun x := {
    toFun := fun y => ∑ i, x i * y i
    map_add' := by intros; simp only [Pi.add_apply, mul_add, sum_add_distrib]
    map_smul' := by
      intro c y
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum,mul_assoc]

private theorem pairing_inj (O : Finset (Point m)) : Function.Injective (pairing O) := by
  intro x y he
  funext i
  have hh := DFunLike.congr_fun he (Pi.single i 1)
  simpa [pairing, Pi.single_apply] using hh

private theorem shortened_dual_le (hr : r < m) (O : Finset (Point m)) :
    obsRank r O + defect (m-1-r) Oᶜ ≤ O.card := by
  let d := m-1-r
  let W := LinearMap.range (test r O)
  let A := LinearMap.ker (test d Oᶜ)
  let f := (pairing O).comp ((test d O).domRestrict A)
  have hf (a : A) : f a ∈ W.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨b,rfl⟩
    change (∑ i : O, eval a.val i.val * eval b i.val) = 0
    rw [sum_coe_sort O (fun i => eval a.val i * eval b i)]
    have hz := (rm_dual hr _).mpr (mem_rm.mpr ⟨a.val,rfl⟩)
    refine Eq.trans ?_ (hz (eval b) (mem_rm.mpr ⟨b,rfl⟩))
    exact sum_subset (subset_univ O) fun i _ hi =>
      mul_eq_zero_of_left (mem_test_ker.mp a.property i (mem_compl.mpr hi)) _
  let g := f.codRestrict W.dualAnnihilator hf
  have hg : Function.Injective g := by
    intro a b he
    have hh : test d O a.val = test d O b.val := pairing_inj O (congrArg Subtype.val he)
    apply Subtype.ext
    apply (defect_zero_iff d _).mp (full m d)
    funext x
    change eval a.val x.val = eval b.val x.val
    by_cases h : x.val ∈ O
    · exact congrFun hh ⟨_,h⟩
    · rw [mem_test_ker.mp a.property x.val (mem_compl.mpr h),
          mem_test_ker.mp b.property x.val (mem_compl.mpr h)]
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [finrank_pi,Fintype.card_coe] at he
  exact (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hg) _).trans_eq he

theorem mask_duality (hr : r < m) (O : Finset (Point m)) :
    obsRank r O + defect (m-1-r) Oᶜ = O.card := by
  have h₁ := shortened_dual_le hr O
  have h₂ := shortened_dual_le (m:=m) (r:=m-1-r) (by omega) Oᶜ
  rw [compl_compl,show m-1-(m-1-r) = r by omega,card_compl,card_point] at h₂
  have h₃ := rank_nullity r O
  have h₄ := rank_nullity (m-1-r) Oᶜ
  have h₅ := k_dual hr
  have h₆ := card_le_univ O
  rw [card_point] at h₆
  omega

theorem dual_rate (hr : r < m) : rate m (m-1-r) = 1 - rate m r := by
  have h : (K m r:ℝ) + K m (m-1-r) = N m := by exact_mod_cast k_dual hr
  have he : rate m r + rate m (m-1-r) = 1 := by
    rw [rate,rate,← add_div,h,div_self (N_pos_cast _).ne']
  linarith

theorem dual_redundancy (hr : r < m) (p : ℝ) :
    iid p (redundancy m r) = iid (1-p) (mean m (m-1-r)) := by
  let e : Finset (Point m) ≃ Finset (Point m) :=
    ⟨fun S => Sᶜ,fun S => Sᶜ,compl_compl,compl_compl⟩
  apply Fintype.sum_equiv e
  intro O
  have hh : (obsRank r O:ℝ) + defect (m-1-r) Oᶜ = O.card := by
    exact_mod_cast mask_duality hr O
  dsimp only [mass,e,Equiv.coe_fn_mk,mean,redundancy]
  rw [card_compl,Nat.sub_sub_self (card_le_univ _),sub_sub_cancel,mul_comm ((1-p)^_)]
  congr 1
  linarith only [hh]

theorem critical_duality (hr : r < m) :
    iid (rate m r) (mean m r) = iid (rate m (m-1-r)) (mean m (m-1-r)) := by
  rw [critical_identity, dual_redundancy hr, dual_rate hr]

theorem square_of_small (m r : ℕ) (hb : balance m r ≤ 8 * scale m) : Square m r := by
  have h := (critical_trivial m r).trans (mul_le_mul_of_nonneg_left hb (N_pos_cast m).le)
  rw [mul_left_comm,scale_mul] at h
  exact h

theorem extended_exterior (c : ℝ) (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, balance m r ≤ 8 * scale m → AtOrder m r c := by
  obtain ⟨u,hu⟩ := recovery_from_mean c hc
  exact ⟨u,fun m hm r hr hb => hu m hm r hr (square_of_small _ _ hb)⟩

/-- It suffices to prove a single iid mean bound in the low half
of the middle band. The coefficient is independent of the sampling gap. -/
def LowerMean : Prop :=
  ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r < m, 8 * scale m < rate m r →
    rate m r ≤ 1/2 → Square m r

theorem scaling_of_lower (h : LowerMean) : UniformScaling := by
  intro c hc
  obtain ⟨u,hu⟩ := recovery_from_mean c hc
  obtain ⟨w,hw⟩ := h
  refine ⟨max u w,fun m hm r hr => hu m ((le_max_left _ _).trans hm) r hr ?_⟩
  have hw' := hw m ((le_max_right _ _).trans hm)
  by_cases hb : balance m r ≤ 8 * scale m
  · exact square_of_small m r hb
  obtain ⟨hl,hh⟩ := lt_min_iff.mp (lt_of_not_ge hb)
  have he : r < m := by
    by_contra ht
    have hu' : K m r = N m := by
      unfold K Index
      rw [Fintype.card_subtype]
      have h' : ∀ I : Point m, I ∈ univ → I.card ≤ r := by
        intro I _
        have := card_le_univ I
        rw [Fintype.card_fin] at this
        omega
      rw [filter_true_of_mem h',card_univ,card_point]
    rw [rate,hu',div_self (N_pos_cast _).ne',sub_self] at hh
    exact (not_lt_of_ge (by unfold scale; positivity)) hh
  rcases le_total (rate m r) (1/2) with hlow|hhigh
  · exact hw' r he hl hlow
  · have hs := hw' (m-1-r) (by omega) (by rwa [dual_rate he]) (by rw [dual_rate he]; linarith)
    unfold Square at hs ⊢
    rwa [critical_duality he]

theorem lower_of_comparisons
    (h : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r < m, 8 * scale m < rate m r →
      rate m r ≤ 1/2 → ComparisonInput m r) : LowerMean := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,fun m hm r hr hl hh => critical_iid m r (fun _ => hu m hm r hr hl hh)⟩

/-- The lower band even contains an infinite feasible family
under the stronger factor-eight cutoff, with both sampling laws. -/
theorem lower_nonempty (j : ℕ) (hj : 200000 ≤ 2*j+1) :
    8 * scale (2*j+1) < rate (2*j+1) j ∧ rate (2*j+1) j ≤ 1/2 ∧
    rate (2*j+1) j + gapSize (2*j+1) 1 ≤ 1 ∧
    K (2*j+1) j + ⌈(N (2*j+1):ℝ)*gapSize (2*j+1) 1⌉₊ ≤ N (2*j+1) := by
  let m := 2*j+1
  have hm : (200000:ℝ) ≤ m := by exact_mod_cast hj
  have he : scale m < 1/16 := by
    rw [scale, show (N m:ℝ) = (2:ℝ)^m by simp [N],
      ← Real.rpow_natCast_mul (by norm_num)]
    have hb : (1:ℝ)/16 = (2:ℝ)^(-(4:ℝ)) := by
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    rw [hb]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    linarith only [hm]
  have hg := (middle_nonempty j (by omega)).2
  refine ⟨?_,(half_rate j).le,hg,?_⟩
  · rw [half_rate]
    change 8 * scale m < 1/2
    linarith
  · change rate m j + gapSize m 1 ≤ 1 at hg
    have hb := mul_le_mul_of_nonneg_left hg (N_pos_cast m).le
    rw [mul_add,N_mul_rate,mul_one] at hb
    have hu := K_le_N m j
    have hQ : ⌈(N m:ℝ)*gapSize m 1⌉₊ ≤ N m - K m j := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub hu]
      linarith only [hb]
    change K m j + ⌈(N m:ℝ)*gapSize m 1⌉₊ ≤ N m
    omega

end
end RM
