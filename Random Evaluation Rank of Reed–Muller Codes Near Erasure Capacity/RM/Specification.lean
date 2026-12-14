import RM.Unconditional

/-! Independent statement of Theorem 1. No project symbol occurs in the
definitions or in the statement full. Point x records the locations of ones. -/
namespace RM.Specification
open Finset
noncomputable section
abbrev X (m : ℕ) := Finset (Fin m)
abbrev A (m r : ℕ) := {I : Finset (Fin m) // I.card ≤ r} → ZMod 2
variable {m r : ℕ}

def f (a : A m r) (x : X m) : ZMod 2 :=
  ∑ I : {I : Finset (Fin m) // I.card ≤ r},
    a I * ∏ j ∈ I.val, if j ∈ x then (1:ZMod 2) else 0

def vanish (r : ℕ) (O : Finset (X m)) : Submodule (ZMod 2) (A m r) where
  carrier := {a | ∀ x ∈ O, f a x = 0}
  add_mem' := by
    intro a b ha hb x hx
    simp only [f,Pi.add_apply,add_mul,sum_add_distrib]
    exact (congrArg₂ (· + ·) (ha x hx) (hb x hx)).trans (add_zero _)
  zero_mem' := by intro x _; simp [f]
  smul_mem' := by
    intro c a ha x hx
    simp only [f,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    exact (congrArg (c * ·) (ha x hx)).trans (mul_zero _)

def d (r : ℕ) (O : Finset (X m)) := (Module.finrank (ZMod 2) (vanish r O):ℝ)
def fails (r : ℕ) (O : Finset (X m)) : ℝ := by
  classical
  exact if ∃ a : A m r, a ≠ 0 ∧ ∀ x ∈ O, f a x = 0 then 1 else 0

theorem evaluation (a : A m r) (x : X m) : f a x = RM.eval a x := by
  apply sum_congr rfl
  intro I _
  by_cases h : I.val ⊆ x
  · rw [if_pos h,prod_eq_one (fun j hj => if_pos (h hj)),mul_one]
  · obtain ⟨j,hj,hx⟩ := Finset.not_subset.mp h
    rw [if_neg h,prod_eq_zero hj (if_neg hx),mul_zero]

theorem nullity (O : Finset (X m)) :
    d r O = ((RM.K m r - RM.obsRank r O : ℕ) : ℝ) := by
  have he : vanish r O = LinearMap.ker (RM.test r O) := by
    ext a
    change (∀ x ∈ O, f a x = 0) ↔ _
    simp only [evaluation,RM.mem_test_ker]
  have hk := RM.rank_nullity r O
  rw [d,he,show RM.K m r - RM.obsRank r O = RM.defect r O by omega]
  rfl

theorem failure (O : Finset (X m)) : fails r O = RM.receivedCollision m r O := by
  rw [RM.collision_eq]
  have he : (∃ a : A m r, a ≠ 0 ∧ ∀ x ∈ O, f a x = 0) ↔ RM.bad m r O := by
    simp only [evaluation,RM.bad,RM.ambiguity]
  unfold fails RM.fail RM.indicatorOf
  by_cases hb : RM.bad m r O
  · rw [if_pos (he.mpr hb), if_pos hb]
  · rw [if_neg (mt he.mp hb), if_neg hb]

theorem full : ∀ c : ℝ, 0 < c → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m,
    let n : ℕ := 2^m
    let k := ∑ j ∈ range (r+1), Nat.choose m j
    let R : ℝ := k/(n:ℝ)
    let L := fun j => (univ : Finset (X m)).powersetCard j
    let F := fun (p : ℝ) (O : Finset (X m)) => p^O.card * (1-p)^(n-O.card)
    let B := 9*(n:ℝ)^(1-21/1000000:ℝ)
    let δ := Real.exp (-((n:ℝ)^(4973/10000:ℝ)))
    (∑ O, F R O * d r O) ≤ B ∧
    (∑ O ∈ L k, d r O) / (n.choose k:ℝ) ≤ B ∧
    (∀ p : ℝ, R+c*(n:ℝ)^(-(1/50000:ℝ)) ≤ p → p ≤ 1 →
      (∑ O, F p O * fails r O) ≤ δ) ∧
    (∀ j : ℕ, k + ⌈c*(n:ℝ)^(1-1/50000:ℝ)⌉₊ ≤ j → j ≤ n →
      (∑ O ∈ L j, fails r O) / (n.choose j:ℝ) ≤ δ) := by
  intro c hc
  obtain ⟨u,h⟩ := RM.main_theorem c hc
  refine ⟨u,fun m hm r hr => ?_⟩
  have eq : c*((2^m:ℕ):ℝ)^(1-1/50000:ℝ) =
      ((2^m:ℕ):ℝ)*(c*((2^m:ℕ):ℝ)^(-(1/50000:ℝ))) := by
    rw [sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_one,mul_left_comm]
  simpa only [RM.paper,← RM.dim_formula,nullity,failure,eq] using h m hm r hr

/-- An infinite family in the central branch with both sample slots feasible,
for every fixed positive multiplier. -/
theorem witness (c : ℝ) (hc : 0 < c) (j : ℕ) (hm : 10^24 ≤ 2*j+1)
    (hj : 200000*c ≤ ((2*j+1:ℕ):ℝ)) :
    let n := 2*j+1
    RM.centralCut n ≤ RM.balance n j ∧
    RM.rate n j + RM.gapSize n c ≤ 1 ∧
    RM.K n j + ⌈(RM.N n:ℝ)*RM.gapSize n c⌉₊ ≤ RM.N n := by
  let n := 2*j+1
  have hn : (10^24:ℝ) ≤ n := by exact_mod_cast hm
  have hpos := RM.N_pos_cast n
  have hrate : RM.rate n j = 1/2 := RM.half_rate j
  have cut : RM.centralCut n ≤ RM.balance n j := by
    rw [RM.balance,hrate,show (1:ℝ)-1/2=1/2 by norm_num,min_self,RM.centralCut,
      show (RM.N n:ℝ)=(2:ℝ)^n by simp [RM.N],←Real.rpow_natCast_mul (by norm_num),
      show (1:ℝ)/2=(2:ℝ)^(-(1:ℝ)) by norm_num]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hn]
  have hg : RM.gapSize n c ≤ 1/2 := by
    rw [RM.gapSize,Real.rpow_neg hpos.le,←div_eq_mul_inv,div_le_iff₀ (by positivity),
      Real.rpow_def_of_pos hpos, show (RM.N n:ℝ)=(2:ℝ)^n by simp [RM.N],Real.log_pow]
    have hl := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) n)
    change 200000*c ≤ (n:ℝ) at hj
    linarith only [hl,hj,hc,Real.add_one_le_exp ((n:ℝ)*Real.log 2*(1/50000))]
  have hh : RM.rate n j + RM.gapSize n c ≤ 1 := by rw [hrate]; linarith only [hg]
  refine ⟨cut,hh,?_⟩
  have hb := mul_le_mul_of_nonneg_left hh hpos.le
  rw [mul_add,RM.N_mul_rate,mul_one] at hb
  have hu := RM.K_le_N n j
  have hQ : ⌈(RM.N n:ℝ)*RM.gapSize n c⌉₊ ≤ RM.N n - RM.K n j := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hu]
    linarith only [hb]
  change RM.K n j + ⌈(RM.N n:ℝ)*RM.gapSize n c⌉₊ ≤ RM.N n
  omega

end
end RM.Specification
