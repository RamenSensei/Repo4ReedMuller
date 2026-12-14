import RM.Explicit
import RM.ExternalAudit
open RM.ExternalAudit Finset
example :
  ∀ c : ℝ, 0 < c → ∀ m : ℕ, max (10^24) ⌈10000000 * (Real.log (1/c) / Real.log 2)⌉₊ ≤ m → ∀ r : ℕ, r ≤ m →
  let n : ℕ := 2 ^ m
  let k := ∑ j ∈ Finset.range (r+1), Nat.choose m j
  let R := (k:ℝ) / (n:ℝ)
  let ε := c * (n:ℝ) ^ (-((1:ℝ)/50000))
  let D := fun S : Finset (X m) =>
    ((k - Module.finrank (ZMod 2) (LinearMap.range (mat r S)) : ℕ) : ℝ)
  let b := (9:ℝ) * (n:ℝ)^((1:ℝ)-(21:ℝ)/1000000)
  let δ := Real.exp (-((n:ℝ)^((4973:ℝ)/10000)))
  let L := fun j => Finset.powersetCard j (Finset.univ : Finset (X m))
  let w := fun (p : ℝ) (S : Finset (X m)) =>
    p ^ (Finset.card S) * ((1:ℝ)-p) ^ (n-Finset.card S)
  (∑ S, w R S * D S) ≤ b ∧
  (∑ S ∈ L k, D S) / (Nat.choose n k:ℝ) ≤ b ∧
  (∀ p : ℝ, R+ε ≤ p → p ≤ 1 → (∑ S, w p S * lost r S) ≤ δ) ∧
  (∀ j : ℕ, k + Nat.ceil ((n:ℝ)*ε) ≤ j → j ≤ n →
    (∑ S ∈ L j, lost r S) / (Nat.choose n j:ℝ) ≤ δ) := RM.Explicit.main_theorem
#print axioms RM.Explicit.main_theorem
