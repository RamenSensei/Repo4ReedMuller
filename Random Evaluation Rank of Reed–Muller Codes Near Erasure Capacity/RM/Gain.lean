import RM.Overlap

noncomputable section
namespace RM.Overlap

/-- Explicit tolerances replacing the asymptotic errors. The last two
bounds are the two distinct binomial margins in the manuscript. -/
structure Margins (R p τ ε a L b : ℝ) : Prop where
  positive : 0 < a
  low : a ≤ R
  high : R ≤ 1 - a
  Lpos : 0 ≤ L
  τmin : 0 ≤ τ
  τmax : τ ≤ 1
  τsq : τ^2 ≤ a/100000
  εmin : 0 ≤ ε
  εmax : ε ≤ 1/100000
  near : |p-R| ≤ a/2000000
  overlap : b ≤ R * (1-(1-L)/4000)
  gap : 11*a/50000 ≤ R-L

variable {R p τ ε a L b : ℝ}

theorem Margins.p_pos (h : Margins R p τ ε a L b) : 0 < p := by
  linarith only [h.positive, h.low, (abs_le.mp h.near).1]

theorem Margins.L_high (h : Margins R p τ ε a L b) : L ≤ 1-a := by
  linarith only [h.positive,h.high,h.gap]

theorem Margins.coefficient (h : Margins R p τ ε a L b) :
    0 < p - (1+a/65536)*L ∧ p - (1+a/65536)*L ≤ 1 := by
  have ha := h.positive
  have hL := h.Lpos
  have h₁ := mul_le_mul_of_nonneg_left (show L ≤ 1 by linarith [h.L_high]) ha.le
  constructor
  · linarith only [ha,h₁,h.gap,(abs_le.mp h.near).1]
  · linarith only [ha,hL,mul_nonneg ha.le hL,h.high,(abs_le.mp h.near).2]


theorem Margins.power_ratio (h : Margins R p τ ε a L b) :
    b/p ≤ 1-(1-L)/5000 := by
  have ha := h.positive
  have hL := h.Lpos
  have hR : a/2 ≤ R*(1-L) := by
    rcases le_total R (1/2) with h'|h'
    · have h'' : 1/2 ≤ 1-L := by linarith only [h',h.gap,ha]
      linarith only [h.low, mul_le_mul_of_nonneg_left h'' (ha.le.trans h.low)]
    · have h'' : a ≤ 1-L := by linarith only [h.L_high]
      linarith only [h'', mul_le_mul_of_nonneg_right h' (ha.le.trans h'')]
  rw [div_le_iff₀ h.p_pos]
  have hdiff : R-p ≤ a/2000000 := by linarith only [(abs_le.mp h.near).1]
  have hq := mul_le_mul_of_nonneg_right hdiff
    (show 0 ≤ 1-(1-L)/5000 by linarith only [hL])
  have hr := mul_nonneg ha.le (show 0 ≤ 1-L by linarith only [ha,h.L_high])
  linarith only [h.overlap,hR,hq,hr,ha]

theorem Margins.scalar (h : Margins R p τ ε a L b) :
    1+a/65536 ≤ 1/((1+τ)/2) - b/(4*p*((1+τ)/2)^2) - ε/((1+τ)/2)*(1-L) := by
  have ht := h.τmin
  have hp := h.p_pos
  have ha := h.positive
  have hL : a ≤ 1-L := by linarith only [h.L_high]
  have hid : 1/((1+τ)/2) - b/(4*p*((1+τ)/2)^2)
      = 1 + (1-τ^2-b/p)/(1+τ)^2 := by field_simp; ring
  have hv : ε/((1+τ)/2) ≤ 2/100000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht,h.εmax]
  have hs : (1+τ)^2 ≤ 4 := by nlinarith only [ht,h.τmax]
  have hb : (1-L)/25000 ≤ (1-τ^2-b/p)/(1+τ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h.τsq,h.power_ratio,ha,hL,mul_le_mul_of_nonneg_left hs (ha.le.trans hL)]
  rw [hid]
  linarith only [hb,ha,hL,mul_le_mul_of_nonneg_right hv (ha.le.trans hL)]


/-- The factor 1 + κ from the moments of the actual binomial cell rates.
The argument starts from a pointwise lower envelope for independent ranks.
The estimate that couples a sample from the dependency support to an
independent sample is a separate step. -/
theorem gain {d u : ℕ} (hu : u ≤ d) (hd : 0 < d) {r : ℤ}
    (h : Margins R p τ ε a (rate d r) ((rate d r)^(rho d u)))
    {x : ℝ} (hx : 0 ≤ x) :
    (1+a/65536) * rate d r * x ≤
      x/((1+τ)/2) * avg (1/2) u
        (fun i => rankFloor (p*((1+τ)/2)) ε (rate (d-u) (r-i))) := by
  let y := (1+τ)/2
  have ht := h.τmin
  have hp := h.p_pos
  have hy : 0 < y := by unfold y; positivity
  have hρ : 0 ≤ rho d u :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hu)) (by positivity)
  have he := average_floor (c:=p*y) (mul_pos hp hy) h.εmin hu hd r
  apply le_trans _ (mul_le_mul_of_nonneg_left he (div_nonneg hx hy.le))
  rw [Real.rpow_add_of_nonneg h.Lpos (by norm_num) hρ,Real.rpow_one]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.scalar h.Lpos) hx)
  unfold y
  exact le_of_eq (by field_simp)

/-- Sufficient local hypotheses for the rank-loss estimate in the
signed comparison. The first premise is the rank comparison after
puncturing. The second is the expected rank bound after thinning and
coupling. These two hypotheses remain distinct from the numerical gain. -/
theorem loss {d u : ℕ} (hu : u ≤ d) (hd : 0 < d) {r : ℤ}
    (h : Margins R p τ ε a (rate d r) ((rate d r)^(rho d u)))
    {x n old new localRank err : ℝ} (hx : 0 ≤ x)
    (hproj : (n+1)*old-n*new ≤ p*x-localRank)
    (hcell : x/((1+τ)/2) * avg (1/2) u
        (fun i => rankFloor (p*((1+τ)/2)) ε (rate (d-u) (r-i))) ≤ localRank + err) :
    (n+1)*old-n*new ≤ (p-(1+a/65536)*rate d r)*x + err := by
  linarith only [hproj,hcell,gain hu hd h hx]

end RM.Overlap

