import RM.Mask
import RM.IsoTail

/-! Independent, site-specific biases. The variance inequality is proved
by eliminating one variable at a time. The refresh path is polynomial. -/
namespace RM.Noise
open Finset Support
noncomputable section
variable {E : Type} [DecidableEq E]

def expect (S : Finset E) (b : E → ℝ) (g : Finset E → ℝ) : ℝ :=
  ∑ Y ∈ S.powerset, (∏ j ∈ Y, b j) * (∏ j ∈ S \ Y, (1-b j)) * g Y

def diff (g : Finset E → ℝ) (k : E) (Y : Finset E) : ℝ :=
  g (insert k Y) - g (Y.erase k)

def grad (S : Finset E) (b : E → ℝ) (g : Finset E → ℝ) (k : E) : ℝ :=
  expect S b (diff g k)

theorem const_bias (S : Finset E) (p : ℝ) (g : Finset E → ℝ) :
    expect S (fun _ => p) g = avg S p g := by
  apply sum_congr rfl
  intro Y hY
  simp only [prod_const,card_sdiff_of_subset (mem_powerset.mp hY)]

@[simp] theorem empty (b : E → ℝ) (g : Finset E → ℝ) : expect ∅ b g = g ∅ := by
  simp [expect]

theorem split {j : E} {S : Finset E} (hj : j ∉ S) (b : E → ℝ) (g : Finset E → ℝ) :
    expect (insert j S) b g = (1-b j) * expect S b g +
      b j * expect S b (fun O => g (insert j O)) := by
  unfold expect
  rw [sum_powerset_insert hj, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro Y hY
    have hn := notMem_mono (mem_powerset.mp hY) hj
    have he : insert j S \ Y = insert j (S \ Y) := by
      ext k
      by_cases h : k = j
      · simp [h,hn]
      · simp [h]
    rw [he,prod_insert (by simp [hj])]
    ring
  · apply sum_congr rfl
    intro Y hY
    have hn := notMem_mono (mem_powerset.mp hY) hj
    have he : insert j S \ insert j Y = S \ Y := by
      ext k
      by_cases h : k = j
      · simp [h,hj]
      · simp [h]
    rw [he,prod_insert hn]
    ring

theorem grad_self {j : E} {S : Finset E} (hj : j ∉ S) (b : E → ℝ) (g : Finset E → ℝ) :
    grad (insert j S) b g j = expect S b (fun O => g (insert j O)) - expect S b g := by
  have he : expect S b (diff g j) =
      expect S b (fun O => g (insert j O)) - expect S b g := by
    unfold expect
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro Y hY
    rw [diff,erase_eq_of_notMem (notMem_mono (mem_powerset.mp hY) hj),mul_sub]
  rw [grad,split hj]
  have hc : (fun O => diff g j (insert j O)) = diff g j := by
    funext O
    simp [diff]
  rw [hc,he]
  ring

theorem grad_other {j k : E} {S : Finset E} (hj : j ∉ S) (hk : k ∈ S)
    (b : E → ℝ) (g : Finset E → ℝ) :
    grad (insert j S) b g k = (1-b j) * grad S b g k +
      b j * grad S b (fun O => g (insert j O)) k := by
  have hne : j ≠ k := fun he => hj (he ▸ hk)
  unfold grad
  rw [split hj]
  simp only [diff,erase_insert_of_ne hne,insert_comm k j]
  rfl

theorem derivative (S : Finset E) (b : ℝ → E → ℝ) (v : E → ℝ) (t : ℝ)
    (hb : ∀ j, HasDerivAt (fun z => b z j) (v j) t) (g : Finset E → ℝ) :
    HasDerivAt (fun z => expect S (b z) g) (∑ k ∈ S, v k * grad S (b t) g k) t := by
  induction S using Finset.induction_on generalizing g with
  | empty => simpa using hasDerivAt_const t (g ∅)
  | @insert j S hj ih =>
    let g₁ := fun O => g (insert j O)
    have h := ((((hb j).const_sub 1).mul (ih g)).add ((hb j).mul (ih g₁)))
    have hh : (∑ k ∈ S, v k * grad (insert j S) (b t) g k) =
        (1 - b t j) * (∑ k ∈ S, v k * grad S (b t) g k) +
        b t j * (∑ k ∈ S, v k * grad S (b t) g₁ k) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      rw [grad_other hj hk]
      unfold g₁
      ring
    rw [show (fun z => expect (insert j S) (b z) g) =
      (fun z => (1-b z j) * expect S (b z) g + b z j * expect S (b z) g₁)
      from funext (fun z => split hj (b z) g), sum_insert hj, grad_self hj, hh]
    convert h using 1
    all_goals first | rfl | (unfold g₁; ring)

private theorem mix_sq {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (x y : ℝ) :
    ((1-u)*x+u*y)^2 ≤ (1-u)*x^2 + u*y^2 := by
  linarith only [mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (sq_nonneg (x-y))]

theorem bessel (S : Finset E) (b : E → ℝ) (hb : ∀ j, b j ∈ Set.Icc (0:ℝ) 1)
    (g : Finset E → ℝ) (hg : ∀ O, |g O| ≤ 1) :
    (expect S b g)^2 + (∑ k ∈ S, b k * (1-b k) * (grad S b g k)^2) ≤ 1 := by
  induction S using Finset.induction_on generalizing g with
  | empty =>
    rw [empty, sum_empty, add_zero]
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg ∅) 2
  | @insert j S hj ih =>
    let g₁ := fun O => g (insert j O)
    have he : (∑ k ∈ S, b k * (1-b k) * (grad (insert j S) b g k)^2) ≤
        (1-b j) * (∑ k ∈ S, b k * (1-b k) * (grad S b g k)^2) +
        b j * (∑ k ∈ S, b k * (1-b k) * (grad S b g₁ k)^2) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro k hk
      rw [grad_other hj hk]
      have h := mul_le_mul_of_nonneg_left (mix_sq (hb j) (grad S b g k) (grad S b g₁ k))
        (mul_nonneg (hb k).1 (sub_nonneg.mpr (hb k).2))
      exact h.trans_eq (by unfold g₁; ring)
    rw [split hj, sum_insert hj, grad_self hj]
    change ((1-b j)*expect S b g+b j*expect S b g₁)^2 +
      (b j * (1-b j) * (expect S b g₁ - expect S b g)^2 + _) ≤ 1
    linarith only [he, mul_le_mul_of_nonneg_left (ih g hg) (sub_nonneg.mpr (hb j).2),
      mul_le_mul_of_nonneg_left (ih g₁ (fun O => hg (insert j O))) (hb j).1]

theorem congr_bias (S : Finset E) {b c : E → ℝ} (h : ∀ j ∈ S, b j = c j)
    (g : Finset E → ℝ) : expect S b g = expect S c g := by
  apply sum_congr rfl
  intro Y hY
  rw [prod_congr rfl (fun k hk => h k (mem_powerset.mp hY hk)),
    prod_congr (s₁:=S \ Y) rfl (fun k hk => congrArg (fun x : ℝ => 1-x) (h k (mem_sdiff.mp hk).1))]

def bit (O : Finset E) (j : E) : ℝ := if j ∈ O then 1 else 0
def bias (p t : ℝ) (O : Finset E) (j : E) : ℝ := p + t * (bit O j - p)

theorem one (S : Finset E) {O : Finset E} (hO : O ⊆ S) (p : ℝ) (g : Finset E → ℝ) :
    expect S (bias p 1 O) g = g O := by
  induction S using Finset.induction_on generalizing O g with
  | empty => simp [subset_empty.mp hO]
  | @insert j S hj ih =>
    rw [split hj]
    by_cases hj' : j ∈ O
    · have h : O.erase j ⊆ S := by
        intro k hk
        exact (mem_insert.mp (hO (mem_erase.mp hk).2)).resolve_left (mem_erase.mp hk).1
      have hh : ∀ k ∈ S, bias p 1 O k = bias p 1 (O.erase j) k := by
        intro k hk
        simp [bias,bit,show k ≠ j from fun he => hj (he ▸ hk)]
      rw [congr_bias S hh (fun Y => g (insert j Y)),ih h,insert_erase hj',
        show bias p 1 O j = 1 by simp [bias,bit,hj']]
      ring
    · have h : O ⊆ S := by
        intro k hk
        exact (mem_insert.mp (hO hk)).resolve_left (fun he => hj' (he ▸ hk))
      rw [ih h, show bias p 1 O j = 0 by simp [bias,bit,hj']]
      ring

theorem stationarity (S : Finset E) (p t : ℝ) (g : Finset E → ℝ) :
    avg S p (fun O => expect S (bias p t O) g) = avg S p g := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp
  | @insert j S hj ih =>
    let g₁ := fun O => g (insert j O)
    let f := fun O => expect S (bias p t O) g
    let f₁ := fun O => expect S (bias p t O) g₁
    let a := p + t * (0-p)
    let c := p + t * (1-p)
    have h₀ : avg S p (fun O => expect (insert j S) (bias p t O) g) =
        (1-a) * avg S p f + a * avg S p f₁ := by
      unfold avg
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro O hO
      dsimp only
      rw [split hj,show bias p t O j = a by simp [bias,bit,notMem_mono (mem_powerset.mp hO) hj,a]]
      unfold f f₁ g₁
      ring
    have h₁ : avg S p (fun O => expect (insert j S) (bias p t (insert j O)) g) =
        (1-c) * avg S p f + c * avg S p f₁ := by
      unfold avg
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro O _
      have hh : ∀ k ∈ S, bias p t (insert j O) k = bias p t O k := by
        intro k hk
        simp [bias,bit,show k ≠ j from fun he => hj (he ▸ hk)]
      dsimp only
      rw [split hj,show bias p t (insert j O) j = c by simp [bias,bit,c],
        congr_bias S hh,congr_bias S hh]
      unfold f f₁ g₁
      ring
    rw [avg_insert hj,avg_insert hj p g,h₀,h₁]
    unfold f f₁
    rw [ih,ih]
    unfold a c g₁
    ring

theorem bias_range {p t : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (O : Finset E) (j : E) :
    bias p t O j ∈ Set.Icc (0:ℝ) 1 ∧
    (1-t)*p*(1-p) ≤ bias p t O j * (1-bias p t O j) := by
  have hb : bit O j ∈ Set.Icc (0:ℝ) 1 := by unfold bit; split <;> norm_num
  have hh := mix_sq ht p (bit O j)
  unfold bias
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [mul_nonneg ht.1 hb.1,mul_nonneg (sub_nonneg.mpr ht.2) hp.1]
  · linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hb.2),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hp.2)]
  · linarith only [hh, mul_nonneg ht.1 (mul_nonneg hb.1 (sub_nonneg.mpr hb.2))]

theorem grad_erase {j : E} {S : Finset E} (hj : j ∈ S) (p t : ℝ)
    (g : Finset E → ℝ) (O : Finset E) :
    grad S (bias p t (O.erase j)) g j = grad S (bias p t O) g j := by
  have hh : ∀ k ∈ S.erase j, bias p t (O.erase j) k = bias p t O k := by
    intro k hk
    simp [bias,bit,(mem_erase.mp hk).1]
  conv_lhs => arg 1; rw [← insert_erase hj]
  conv_rhs => arg 1; rw [← insert_erase hj]
  rw [grad_self (notMem_erase _ _),grad_self (notMem_erase _ _),
    congr_bias _ hh,congr_bias _ hh]

end
end RM.Noise
