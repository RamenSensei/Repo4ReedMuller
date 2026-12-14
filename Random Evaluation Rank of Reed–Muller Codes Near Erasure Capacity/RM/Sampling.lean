import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace RM
open Finset
noncomputable section
variable {E : Type} [Fintype E]

/-- Probability of the particular observed mask, including at the endpoints. -/
def mass (p : ℝ) (O : Finset E) : ℝ :=
  p^O.card * (1-p)^(Fintype.card E - O.card)

def iid (p : ℝ) (f : Finset E → ℝ) : ℝ := ∑ O, mass p O * f O

def fixed (k : ℕ) (f : Finset E → ℝ) : ℝ :=
  (∑ O ∈ (univ : Finset E).powersetCard k, f O) / ((Fintype.card E).choose k : ℝ)

theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (O : Finset E) : 0 ≤ mass p O := by
  unfold mass
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

theorem fixed_const {k : ℕ} (hk : k ≤ Fintype.card E) (c : ℝ) :
    fixed k (fun _ : Finset E => c) = c := by
  have hc : (0 : ℝ) < (Fintype.card E).choose k := by exact_mod_cast Nat.choose_pos hk
  simp only [fixed, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c hc.ne'

theorem fixed_add_const {k : ℕ} (hk : k ≤ Fintype.card E) (f : Finset E → ℝ) (c : ℝ) :
    fixed k (fun O => f O + c) = fixed k f + c := by
  unfold fixed
  rw [sum_add_distrib, add_div]
  exact congrArg (_ + ·) (fixed_const hk c)

theorem fixed_nonneg {k : ℕ} {f : Finset E → ℝ} (hf : ∀ O, 0 ≤ f O) :
    0 ≤ fixed k f := div_nonneg (sum_nonneg fun O _ => hf O) (by positivity)

/-- Incidence double count between the two layers. -/
theorem layers {i j : ℕ} (h : i ≤ j) (hj : j ≤ Fintype.card E)
    {f g : Finset E → ℝ} (hfg : ∀ S T, S.card = i → T.card = j → S ⊆ T → f S ≤ g T) :
    fixed i f ≤ fixed j g := by
  classical
  let A := (univ : Finset E).powersetCard i
  let B := (univ : Finset E).powersetCard j
  let n := Fintype.card E
  have hd : (∑ S ∈ A, ∑ T ∈ B, if S ⊆ T then f S else 0) ≤
      ∑ S ∈ A, ∑ T ∈ B, if S ⊆ T then g T else 0 := by
    refine sum_le_sum fun S hs => sum_le_sum fun T ht => ?_
    split
    next ht' => exact hfg S T (mem_powersetCard_univ.mp hs) (mem_powersetCard_univ.mp ht) ht'
    next => exact le_rfl
  have hl : (∑ S ∈ A, ∑ T ∈ B, if S ⊆ T then f S else 0) =
      ((n-i).choose (j-i) : ℝ) * ∑ S ∈ A, f S := by
    rw [mul_sum]
    refine sum_congr rfl fun S hs => ?_
    have he := mem_powersetCard_univ.mp hs
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_powersetCard_subset S univ j
      (subset_univ _) (he.trans_le h), card_univ, he]
  have hr : (∑ S ∈ A, ∑ T ∈ B, if S ⊆ T then g T else 0) =
      (j.choose i : ℝ) * ∑ T ∈ B, g T := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun T ht => ?_
    have he := mem_powersetCard_univ.mp ht
    have hh : A.filter (· ⊆ T) = T.powersetCard i := by
      ext S
      simp only [A, mem_filter, mem_powersetCard, subset_univ,
        true_and, and_comm]
    rw [← sum_filter, hh, sum_const, nsmul_eq_mul, card_powersetCard, he]
  rw [hl, hr] at hd
  have hi : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (h.trans hj)
  have hj' : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have hpos : (0 : ℝ) < j.choose i := by exact_mod_cast Nat.choose_pos h
  have hc : (n.choose j : ℝ) * j.choose i = n.choose i * ((n-i).choose (j-i) : ℝ) := by
    exact_mod_cast Nat.choose_mul h
  apply (div_le_div_iff₀ hi hj').mpr
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = (n.choose i : ℝ) * (((n-i).choose (j-i) : ℝ) * ∑ S ∈ A, f S) := by
      rw [mul_assoc, hc]; ring
    _ ≤ (n.choose i : ℝ) * ((j.choose i : ℝ) * ∑ T ∈ B, g T) :=
      mul_le_mul_of_nonneg_left hd hi.le
    _ = _ := by dsimp [A, B, n]; ring


theorem iid_layers (p : ℝ) (f : Finset E → ℝ) :
    iid p f = iid p (fun O : Finset E => fixed O.card f) := by
  classical
  unfold iid
  rw [← powerset_univ, sum_powerset, sum_powerset]
  refine sum_congr rfl fun k hk => ?_
  have h : k ≤ Fintype.card E := by
    rw [card_univ] at hk
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  let c := p^k * (1-p)^(Fintype.card E - k)
  have hc : ∀ O ∈ (univ : Finset E).powersetCard k, mass p O = c :=
    fun O ho => by unfold mass; rw [mem_powersetCard_univ.mp ho]
  let S := (univ : Finset E).powersetCard k
  calc
    _ = c * ∑ O ∈ S, f O := by
      rw [mul_sum]
      exact sum_congr rfl fun O ho => by rw [hc O ho]
    _ = ∑ _O ∈ S, c * fixed k f := by
      have hh : (0 : ℝ) < (Fintype.card E).choose k := by exact_mod_cast Nat.choose_pos h
      rw [sum_const, nsmul_eq_mul]
      dsimp [S, fixed]
      rw [card_powersetCard, card_univ]
      field_simp
    _ = _ := sum_congr rfl fun O ho => by simp only [hc O ho, mem_powersetCard_univ.mp ho]

theorem mass_sum (E : Type) [Fintype E] (p : ℝ) :
    ∑ O : Finset E, mass p O = 1 := by
  rw [← powerset_univ, sum_powerset, card_univ]
  nth_rw 1 [← one_pow (Fintype.card E) (M := ℝ)]
  have he : (1:ℝ) = p + (1-p) := by ring
  conv_rhs => rw [he, add_pow]
  refine sum_congr rfl fun k _ => ?_
  unfold mass
  rw [sum_powersetCard k univ (fun j => p^j * (1-p)^(Fintype.card E - j)),
    card_univ, nsmul_eq_mul, mul_comm]

omit [Fintype E] in
theorem second_moment (s : Finset E) (p z : ℝ) :
    ∑ O ∈ s.powerset, p^O.card * (1-p)^(s.card-O.card) * ((O.card:ℝ)-z)^2 =
      (s.card:ℝ) * p * (1-p) + (s.card*p-z)^2 := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_powerset_insert hx, card_insert_of_notMem hx]
    calc
      _ = (1-p) * (∑ O ∈ s.powerset, p^O.card * (1-p)^(s.card-O.card) * ((O.card:ℝ)-z)^2)
        + p * (∑ O ∈ s.powerset, p^O.card * (1-p)^(s.card-O.card) * ((O.card:ℝ)-(z-1))^2) := by
          rw [mul_sum, mul_sum]
          congr 1
          · refine sum_congr rfl fun O ho => ?_
            have hl := card_le_card (mem_powerset.mp ho)
            rw [show s.card + 1 - O.card = s.card - O.card + 1 by omega, pow_succ]
            ring
          · refine sum_congr rfl fun O ho => ?_
            have hn := notMem_mono (mem_powerset.mp ho) hx
            rw [card_insert_of_notMem hn, Nat.add_sub_add_right, pow_succ, Nat.cast_add, Nat.cast_one]
            ring
      _ = _ := by rw [ih, ih, Nat.cast_add, Nat.cast_one]; ring

theorem variance (E : Type) [Fintype E] (p : ℝ) :
    iid p (fun O : Finset E => ((O.card:ℝ)-Fintype.card E*p)^2) =
      Fintype.card E * p * (1-p) := by
  simpa only [powerset_univ, card_univ, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero,
      iid, mass] using second_moment (univ : Finset E) p (Fintype.card E*p)

end
end RM
