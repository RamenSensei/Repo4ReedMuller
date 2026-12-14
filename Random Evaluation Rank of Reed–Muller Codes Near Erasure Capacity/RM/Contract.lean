import RM.Semantics

/-! A second statement of the target, expanded independently of the shorthand
AtOrder. Observations are subsets of the Boolean cube, indexed by supports.
Failure here means two distinct messages with identical received symbols. -/
namespace RM
open Finset
noncomputable section

def receivedCollision (m r : ℕ) (O : Finset (Finset (Fin m))) : ℝ := by
  classical
  exact if ∃ a b : Message m r, a ≠ b ∧ ∀ x ∈ O, eval a x = eval b x then 1 else 0

def paper (m r : ℕ) (c : ℝ) : Prop :=
  let n : ℕ := 2^m
  let k := ∑ j ∈ range (r+1), m.choose j
  let R : ℝ := k / (n:ℝ)
  let ε := c * (n:ℝ)^(-(1/50000:ℝ))
  let D := fun O : Finset (Finset (Fin m)) => ((k - obsRank r O : ℕ) : ℝ)
  let b := 9 * (n:ℝ)^(1 - 21/1000000 : ℝ)
  let δ := Real.exp (-((n:ℝ)^(4973/10000 : ℝ)))
  let layer := fun j : ℕ => (univ : Finset (Finset (Fin m))).powersetCard j
  let weight := fun (p : ℝ) (O : Finset (Finset (Fin m))) =>
    p^O.card * (1-p)^(n-O.card)
  (∑ O, weight R O * D O) ≤ b ∧
  (∑ O ∈ layer k, D O) / (n.choose k:ℝ) ≤ b ∧
  (∀ p : ℝ, R+ε ≤ p → p ≤ 1 →
    (∑ O, weight p O * receivedCollision m r O) ≤ δ) ∧
  (∀ j : ℕ, k + ⌈(n:ℝ)*ε⌉₊ ≤ j → j ≤ n →
    (∑ O ∈ layer j, receivedCollision m r O) / (n.choose j:ℝ) ≤ δ)

theorem collision_eq (m r : ℕ) : receivedCollision m r = fail m r := by
  classical
  funext O
  have he : (∃ a b : Message m r, a ≠ b ∧ ∀ x ∈ O, eval a x = eval b x) ↔ bad m r O := by
    rw [bad_iff_collision]
    constructor
    · rintro ⟨a,b,hn,h⟩
      exact ⟨a,b,hn,funext fun x => h x.val x.property⟩
    · rintro ⟨a,b,hn,h⟩
      exact ⟨a,b,hn,fun x hx => congrFun h ⟨x,hx⟩⟩
  simp only [receivedCollision,he,fail,indicatorOf]

theorem paper_iff (m r : ℕ) (c : ℝ) : paper m r c ↔ AtOrder m r c := by
  have he (O : Finset (Point m)) : K m r - obsRank r O = defect r O := by
    have := rank_nullity r O
    omega
  unfold paper
  rw [← dim_formula]
  simp only [AtOrder, iid, fixed, mass, rate, mean, meanBound, errorBound, gapSize, he,
    collision_eq, card_point]
  rfl

theorem uniform_iff : UniformScaling ↔
    ∀ c : ℝ, 0 < c → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, paper m r c := by
  simp only [paper_iff, UniformScaling]

end
end RM
