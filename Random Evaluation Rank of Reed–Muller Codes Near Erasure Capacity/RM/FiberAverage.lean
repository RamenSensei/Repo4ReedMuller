import RM.FiberDiff

/-!
Average the unnormalized rank of the graph cells over the uniform
binary matrix. Its mean on a product mask is the required binomial
mixture. The change in marginal rank caused by a second site is at
most the collision probability.
-/
namespace RM.History
open Finset FiberProduct
noncomputable section

variable {m r u : ℕ}

def Plan.shearMean (a : Plan m r) (i t : ℕ) (hu : u ≤ freeBits m r)
    (O : Finset (Point m)) : ℝ :=
  (∑ A : Mat u (freeBits m r-u), a.shearSum i t hu A O) /
    Fintype.card (Mat u (freeBits m r-u))

theorem Plan.shearMean_le (a : Plan m r) (i : ℕ) (hi : i < a.h) (hr : r < m)
    {t : ℕ} (ht : a.firstOrder i t) (hu : u ≤ freeBits m r) (O : Finset (Point m)) :
    a.shearMean i t hu (O ∩ a.fiber i) ≤ a.fiberRank i O := by
  let B := Mat u (freeBits m r-u)
  have hc : 0 < (Fintype.card B : ℝ) := by unfold B; positivity
  apply (div_le_iff₀ hc).mpr
  have he : (∑ _ : B, (a.fiberRank i O : ℝ)) = a.fiberRank i O * (Fintype.card B : ℝ) := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  rw [← he]
  exact sum_le_sum fun A _ => a.shearSum_le i hi hr ht hu A O

theorem Plan.shearMean_avg (a : Plan m r) (i t : ℕ) (hi : i < a.h)
    (hu : u ≤ freeBits m r) (c : ℝ) :
    Support.avg (a.fiber i) c (a.shearMean i t hu) =
      (N (freeBits m r) : ℝ) * Overlap.avg (1/2) u
        (fun k => cellRank (freeBits m r-u) (a.order i t-k) c) := by
  let B := Mat u (freeBits m r-u)
  have hc : 0 < (Fintype.card B : ℝ) := by unfold B; positivity
  have he : Support.avg (a.fiber i) c (a.shearMean i t hu) =
      (∑ A : B, Support.avg (a.fiber i) c (a.shearSum i t hu A)) / Fintype.card B := by
    simp only [Plan.shearMean,Support.avg,div_eq_mul_inv, ← mul_assoc, mul_sum, ← sum_mul]
    rw [sum_comm]
  rw [he]
  simp only [a.shearSum_avg i t hi]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hc.ne']

theorem Plan.shearMean_change (a : Plan m r) (i t : ℕ) (hi : i < a.h)
    (hu : u ≤ freeBits m r) {x : Point m} (hx : x ∈ a.fiber i) (O : Finset (Point m)) :
    a.shearMean i t hu (insert x O) - a.shearMean i t hu O ∈ Set.Icc (0:ℝ) 1 := by
  have hc : 0 < (Fintype.card (Mat u (freeBits m r-u)) : ℝ) := by positivity
  rw [Plan.shearMean,Plan.shearMean,← sub_div,← sum_sub_distrib]
  refine ⟨div_nonneg (sum_nonneg fun A _ => (a.shearSum_change i t hi hu A hx O).1) hc.le,?_⟩
  apply (div_le_one hc).mpr
  refine le_trans (sum_le_sum fun A _ => (a.shearSum_change i t hi hu A hx O).2) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem Plan.shearMean_mixed (a : Plan m r) (i t : ℕ) (hi : i < a.h)
    (hu : u ≤ freeBits m r) {x z : Point m} (hx : x ∈ a.fiber i) (hz : z ∈ a.fiber i)
    (hne : x ≠ z) (O : Finset (Point m)) :
    (a.shearMean i t hu (insert x O) - a.shearMean i t hu O) -
      (a.shearMean i t hu (insert x (insert z O)) - a.shearMean i t hu (insert z O)) ≤
      1 / (N u : ℝ) := by
  simp only [Plan.shearMean,← sub_div,← sum_sub_distrib]
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum fun A _ => a.shearSum_mixed i t hi hu A hx z O) (Nat.cast_nonneg _)) ?_
  rw [sum_boole]
  exact a.slot_collision i hi hu hx hz hne

/-- Certificate for the product-to-dependency comparison. No condition
on the probability parameter is needed for the polynomial mean identity. -/
theorem Plan.shear_certificate (a : Plan m r) (i : ℕ) (hi : i < a.h) (hr : r < m)
    {t : ℕ} (ht : a.firstOrder i t) (hu : cellBits m r ≤ freeBits m r) (c : ℝ) :
    ∃ H : Finset (Point m) → ℝ,
      (∀ O, H (O ∩ a.fiber i) ≤ a.fiberRank i O) ∧
      (Support.avg (a.fiber i) c H =
        (N (freeBits m r) : ℝ) * Overlap.avg (1/2) (cellBits m r)
          (fun k => cellRank (freeBits m r - cellBits m r) (a.order i t - k) c)) ∧
      (∀ j ∈ a.fiber i, ∀ U ⊆ a.fiber i, j ∉ U →
        H (insert j U) - H U ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ j ∈ a.fiber i, ∀ k ∈ a.fiber i, j ≠ k → ∀ U ⊆ a.fiber i, j ∉ U → k ∉ U →
        (H (insert j U) - H U) - (H (insert j (insert k U)) - H (insert k U)) ≤
          1 / (N (cellBits m r) : ℝ)) :=
  ⟨a.shearMean i t hu,a.shearMean_le i hi hr ht hu,a.shearMean_avg i t hi hu c,
    fun _ hj U _ _ => a.shearMean_change i t hi hu hj U,
    fun _ hj _ hk hne U _ _ _ => a.shearMean_mixed i t hi hu hj hk hne U⟩

end
end RM.History
