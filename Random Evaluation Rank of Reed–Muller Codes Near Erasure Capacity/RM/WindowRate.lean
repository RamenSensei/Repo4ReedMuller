import RM.WindowTilt
import RM.ContactBinomial

/-! Summation of shifted binomial atoms and the two linear margins. -/
namespace RM.Window
open Real Finset Feasible Overlap History.Contact
noncomputable section

variable {d t : ℕ} {p q : ℝ}

private theorem fair_sum (d : ℕ) (f : ℕ → ℝ) :
    avg (1/2) d f = (∑ i ∈ range (d+1), (d.choose i:ℝ)*f i) / 2^d := by
  have hh := fair_powerset (univ : Finset (Fin d)) f
  rw [sum_powerset] at hh
  simpa only [sum_powersetCard _ _ f,card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

private theorem shifted_indices (d t : ℕ) (z : ℝ) :
    let S := (range (d+1)).filter (fun i : ℕ => z < (i:ℝ))
    let T := (range (d+1)).filter (fun i : ℕ => z+t < (i:ℝ))
    ∑ i ∈ S, (d.choose (i+t):ℝ) ≤ ∑ i ∈ T, (d.choose i:ℝ) := by
  intro S T
  let g (i : ℕ) := i+t
  let U := S.filter fun i => i+t ≤ d
  have hg : U.image g ⊆ T := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hs,hg⟩ := mem_filter.mp hi
    have hh := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hg),by
      unfold g; push_cast; linarith only [hh]⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hg (fun i _ _ => Nat.cast_nonneg _))
  rw [sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h : Set.InjOn g ↑U)]
  exact le_of_eq (sum_subset (show U ⊆ S from filter_subset _ _)
    (fun i hi hn => by
      have hh : d < i+t := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
      rw [Nat.choose_eq_zero_of_lt hh,Nat.cast_zero])).symm

theorem Tilt.upper_le (h : Tilt d p t q) (z : ℝ) :
    q * upper d z ≤ upper d (z+t) + 2/3*p^2 := by
  apply le_trans _ (add_le_add_right h.moment _)
  let S := (range (d+1)).filter (fun i : ℕ => z < (i:ℝ))
  have hs : S ⊆ range (d+1) := filter_subset _ _
  rw [upper_sum,upper_sum,fair_sum,mul_div_assoc',mul_div_assoc',← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : ∑ i ∈ S, q^6/12 * (d.choose i:ℝ) * tiltValue d t i ≤
      q^6/12 * ∑ i ∈ range (d+1), (d.choose i:ℝ) * tiltValue d t i := by
    rw [mul_sum]
    simp only [← mul_assoc]
    exact sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by unfold tiltValue; positivity)
  rw [mul_sum]
  apply le_trans _ (add_le_add (shifted_indices d t z) he)
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => h.atom i)

theorem Tilt.retention (h : Tilt d p t q) (j : ℤ) :
    q * Overlap.rate d (j+t) ≤ Overlap.rate d j + 2/3*p^2 := by
  rw [rate_upper,rate_upper]
  have hw := h.upper_le ((d:ℝ)-((j+t:ℤ):ℝ)-1)
  push_cast at hw ⊢
  rwa [show (d:ℝ) - ((j:ℝ)+t) - 1 + t = d - j - 1 by ring] at hw

theorem reflect_rate (d : ℕ) (j : ℤ) :
    1-Overlap.rate d j = Overlap.rate d ((d:ℤ)-1-j) := by
  rw [rate_upper d ((d:ℤ)-1-j)]
  push_cast
  rw [show (d:ℝ) - ((d:ℝ)-1-j) - 1 = j by ring]
  unfold Overlap.rate upper
  conv_lhs => lhs; rw [← avg_const (1/2) 1 d]
  rw [← avg_sub]
  apply avg_agree
  intro i _
  unfold ball cut
  have he : (j:ℝ) < i ↔ ¬ (i:ℤ) ≤ j := by
    rw [not_le]
    exact_mod_cast Iff.rfl
  by_cases hh : (i:ℤ) ≤ j <;> simp [he,hh]


theorem Tilt.coefficients (h : Tilt d p t q) :
    2*p ≤ q ∧ (1-p)*q + (1-p) ≤ 5/4 := by
  have hp : 0 ≤ 1-p := by linarith only [h.half]
  have h₁ : 2*q*(1-p) ≤ 1 := by
    linarith only [mul_nonneg (sq_nonneg (q-1)) hp,h.odds]
  constructor
  · linarith only [h.odds,mul_le_mul_of_nonneg_right h₁ h.qpos.le]
  · linarith only [h.odds,h.positive,mul_nonneg (sq_nonneg (q-1/2)) hp]

theorem Tilt.pair_lower (h : Tilt d p t q) (j : ℤ) :
    p*(1-Overlap.rate d (j+t)) + (1-p)*Overlap.rate d (j-t) ≥
      p*(1-p)+p^2/100 := by
  have hp : 0 ≤ 1-p := by linarith only [h.half]
  have h₁ := mul_le_mul_of_nonneg_left (h.retention j) (mul_nonneg hp h.qpos.le)
  have h₂ := h.retention (j-t)
  rw [sub_add_cancel] at h₂
  have h₃ := congrArg (fun x : ℝ => x * Overlap.rate d (j+t)) h.odds
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ hp,
    mul_le_mul_of_nonneg_right h.coefficients.2 (sq_nonneg p),sq_nonneg p]

theorem Tilt.pair (h : Tilt d (min p (1-p)) t q) (j : ℤ) :
    p*(1-Overlap.rate d (j+t)) + (1-p)*Overlap.rate d (j-t) ≥
      p*(1-p)+(min p (1-p))^2/100 := by
  rcases le_total p (1-p) with hu|hu
  · rw [min_eq_left hu] at h ⊢
    exact h.pair_lower j
  · rw [min_eq_right hu] at h ⊢
    have hh := h.pair_lower ((d:ℤ)-1-j)
    rw [sub_sub_cancel,
      show (d:ℤ)-1-j+t = (d:ℤ)-1-(j-t) by omega,
      show (d:ℤ)-1-j-t = (d:ℤ)-1-(j+t) by omega,
      ← reflect_rate,← reflect_rate, sub_sub_cancel] at hh
    linarith only [hh]

theorem Tilt.raise_lower (h : Tilt d p t q) (j : ℤ) :
    1-Overlap.rate d (j+t) ≥ (1-Overlap.rate d j)*p/2-p^2/4 := by
  have hh := h.retention ((d:ℤ)-1-(j+t))
  rw [show (d:ℤ)-1-(j+t)+t = (d:ℤ)-1-j by omega,← reflect_rate,← reflect_rate] at hh
  have h₁ := mul_le_mul_of_nonneg_right h.coefficients.1 (sub_nonneg.mpr (rate_le_one d j))
  linarith only [hh,h₁,rate_le_one d (j+t),sq_nonneg p]

end
end RM.Window

