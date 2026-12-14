import RM.NoiseCov

/-! Control of many simultaneous covariance terms. The class size
always refers to the original observation. -/
namespace RM.Noise
open Finset Support
noncomputable section
variable {E : Type} [DecidableEq E]

def cost (S : Finset E) (f : Finset E → ℝ) (O : Finset E) :=
  ∑ k ∈ S, hit f k O

def total (S : Finset E) (F : E → Finset E → ℝ) (O : Finset E) :=
  ∑ j ∈ S, cost S (F j) O

structure Flags (S : Finset E) (F : E → Finset E → ℝ) : Prop where
  binary : ∀ j O, F j O = 0 ∨ F j O = 1
  mono : ∀ j, Monotone (F j)
  symmetric : ∀ O j k, hit (F j) k O = hit (F k) j O
  same : ∀ O j k, hit (F j) k O = 1 → cost S (F j) O = cost S (F k) O

variable {S J : Finset E} {F G : E → Finset E → ℝ} {a p u t q B : ℝ}

theorem Flags.diff_nonneg (h : Flags S F) (j k : E) (O : Finset E) :
    0 ≤ diff (F j) k O :=
  sub_nonneg.mpr (h.mono j ((erase_subset _ _).trans (subset_insert _ _)))

theorem Flags.hits (h : Flags S F) (j k : E) (O : Finset E) :
    hit (F j) k O = 0 ∨ hit (F j) k O = 1 := by
  have hn := h.diff_nonneg j k O
  by_cases hk : k ∈ O
  · simp only [hit,bit,if_pos hk,one_mul,diff] at hn ⊢
    rcases h.binary j (insert k O) with hh|hh <;>
      rcases h.binary j (O.erase k) with hh'|hh' <;> simp [hh,hh'] at hn ⊢
    linarith only [hn]
  · simp [hit,bit,hk]

theorem Flags.nonneg (h : Flags S F) (j k : E) (O : Finset E) :
    0 ≤ hit (F j) k O := by
  rcases h.hits j k O with hh|hh <;> simp [hh]

theorem Flags.cost_nonneg (h : Flags S F) (j : E) (O : Finset E) :
    0 ≤ cost S (F j) O := sum_nonneg fun k _ => h.nonneg j k O

theorem Flags.small (h : Flags S F) (hJ : J ⊆ S) (hB : 0 ≤ B)
    (O : Finset E) (k : E) :
    ∑ j ∈ J.filter (fun j => cost S (F j) O ≤ B), hit (F j) k O ≤ B := by
  by_cases hk : cost S (F k) O ≤ B
  · refine le_trans ?_ hk
    unfold cost
    exact (sum_le_sum (s:=J.filter (fun j => cost S (F j) O ≤ B))
      (fun j _ => (h.symmetric O j k).le)).trans
        (sum_le_sum_of_subset_of_nonneg ((filter_subset _ J).trans hJ)
          (fun j _ _ => h.nonneg k j O))
  · refine le_trans (sum_eq_zero ?_).le hB
    intro j hj
    exact (h.hits j k O).resolve_right (fun he =>
      hk ((h.same O j k he) ▸ (mem_filter.mp hj).2))

theorem expect_mono (S : Finset E) {b : E → ℝ} (hb : ∀ j, b j ∈ Set.Icc (0:ℝ) 1)
    {f g : Finset E → ℝ} (h : ∀ O, f O ≤ g O) :
    expect S b f ≤ expect S b g := by
  apply sum_le_sum
  intro O _
  apply mul_le_mul_of_nonneg_left (h O)
  exact mul_nonneg (prod_nonneg fun k _ => (hb k).1)
    (prod_nonneg fun k _ => sub_nonneg.mpr (hb k).2)

def massChange (S : Finset E) (F : E → Finset E → ℝ) (k : E) (O : Finset E) :=
  ∑ j ∈ S, diff (F j) k O

def refreshed (S : Finset E) (F : E → Finset E → ℝ) (p t : ℝ) (O : Finset E) :=
  ∑ k ∈ S, expect S (bias p t O) (massChange S F k)

theorem refreshed_eq (S : Finset E) (F : E → Finset E → ℝ) (p t : ℝ) :
    p * avg S p (refreshed S F p t) = avg S p (total S F) := by
  unfold refreshed total
  rw [avg_sum S p S (fun k O => expect S (bias p t O) (massChange S F k)),
      avg_sum S p S (fun j => cost S (F j)),mul_sum]
  have h (j : E) : avg S p (cost S (F j)) = ∑ k ∈ S, avg S p (hit (F j) k) :=
    avg_sum S p S (hit (F j))
  simp only [h]
  rw [sum_comm (f:=fun j k => avg S p (hit (F j) k))]
  apply sum_congr rfl
  intro k hk
  rw [stationarity]
  unfold massChange
  rw [avg_sum S p S (fun j => diff (F j) k),mul_sum]
  exact sum_congr rfl fun j _ => (hit_avg hk p (F j)).symm

theorem unit_grad (S : Finset E) (ha : 0 < a) (hap : a ≤ p) (haq : a ≤ 1-p)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (O : Finset E) {g : Finset E → ℝ} (hg : ∀ Y, |g Y| ≤ 1) :
    (u*a)^2 * (∑ k ∈ S, (grad S (bias p (1-u^2) O) g k)^2) ≤ 1 := by
  have ht : 1-u^2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by nlinarith only [hu.1,hu.2],sub_le_self _ (sq_nonneg _)⟩
  have hp : p ∈ Set.Icc (0:ℝ) 1 := ⟨ha.le.trans hap,by linarith only [haq,ha]⟩
  have hb := bias_range hp ht O
  have he := bessel S _ (fun j => (hb j).1) g hg
  rw [mul_sum]
  refine le_trans ?_ ((le_add_of_nonneg_left (sq_nonneg _)).trans he)
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply le_trans _ (hb k).2
  rw [sub_sub_cancel,mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul hap haq ha.le (ha.le.trans hap))
    (sq_nonneg _)

private theorem row_aux {x c b z : ℝ} (hb : 0 < b) (hz : 0 < z)
    (hc : b^2 ≤ c) (h : (z*x)^2 ≤ c) : x ≤ (1/(z*b))*c := by
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have he : (x * (z*b))^2 ≤ c^2 := by
    rw [show (x * (z*b))^2 = (z*x)^2*b^2 by ring,sq c]
    exact mul_le_mul h hc (sq_nonneg b) ((sq_nonneg _).trans hc)
  nlinarith only [he,(sq_nonneg _).trans hc]

theorem Flags.row (h : Flags S F) (ha : 0 < a) (hap : a ≤ p) (haq : a ≤ 1-p)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (O : Finset E) {g : Finset E → ℝ} (hg : ∀ Y, |g Y| ≤ 1)
    (j : E) (hB : 0 < B) (hc : B^2 ≤ cost S (F j) O) :
    (∑ k ∈ S, hit (F j) k O * grad S (bias p (1-u^2) O) g k) ≤
      1 / (u*a*B) * cost S (F j) O := by
  apply row_aux hB (mul_pos hu.1 ha) hc
  let v := fun k => hit (F j) k O
  let w := grad S (bias p (1-u^2) O) g
  have he : (∑ k ∈ S, v k ^ 2) = cost S (F j) O := by
    apply sum_congr rfl
    intro k _
    unfold v
    rcases h.hits j k O with hh|hh <;> simp [hh]
  have hh := sum_mul_sq_le_sq_mul_sq S v w
  rw [he] at hh
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (h.cost_nonneg j O) (unit_grad S ha hap haq hu O hg)

theorem Flags.column (h : Flags S F) (hJ : J ⊆ S) (hB : 0 ≤ B)
    {b : E → ℝ} (hb : ∀ j, b j ∈ Set.Icc (0:ℝ) 1) (hq : 0 ≤ q)
    (hg : ∀ j ∈ J, ∀ k O, diff (G j) k O ≤ q * massChange S F k O)
    (O : Finset E) (k : E) :
    ∑ j ∈ J.filter (fun j => cost S (F j) O ≤ B), hit (F j) k O * grad S b (G j) k ≤
      B*q * expect S b (massChange S F k) := by
  let W := expect S b (massChange S F k)
  have hw : 0 ≤ W := by
    have hh : expect S b (fun _ => 0) = 0 := by simp [expect]
    rw [← hh]
    exact expect_mono S hb (fun Y => sum_nonneg fun j _ => h.diff_nonneg j k Y)
  rw [mul_assoc B]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.small hJ hB O k) (mul_nonneg hq hw))
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (h.nonneg _ _ _)
  have hh : q*W = expect S b (fun Y => q * massChange S F k Y) := by
    unfold W expect
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hh]
  exact expect_mono S hb (hg j (mem_filter.mp hj).1 k)

theorem Flags.point (h : Flags S F) (hJ : J ⊆ S) (ha : 0 < a) (hap : a ≤ p)
    (haq : a ≤ 1-p) (hu : u ∈ Set.Ioo (0:ℝ) 1) (hB : 0 < B) (hq : 0 ≤ q)
    (hg : ∀ j ∈ J, ∀ O, |G j O| ≤ 1)
    (hd : ∀ j ∈ J, ∀ k O, diff (G j) k O ≤ q * massChange S F k O)
    (O : Finset E) :
    (∑ j ∈ J, ∑ k ∈ S, hit (F j) k O * grad S (bias p (1-u^2) O) (G j) k) ≤
      B^2*q*refreshed S F p (1-u^2) O + 1/(u*a*B) * total S F O := by
  have ht : 1-u^2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by nlinarith only [hu.1,hu.2],sub_le_self _ (sq_nonneg _)⟩
  have hp : p ∈ Set.Icc (0:ℝ) 1 := ⟨ha.le.trans hap,by linarith only [haq,ha]⟩
  rw [← sum_filter_add_sum_filter_not J (fun j => cost S (F j) O ≤ B^2)]
  apply add_le_add
  · rw [sum_comm,refreshed,mul_sum]
    exact sum_le_sum fun k _ => h.column hJ (sq_nonneg B)
      (fun j => (bias_range hp ht O j).1) hq hd O k
  · have hh : 0 ≤ 1/(u*a*B) := by have := hu.1; positivity
    unfold total
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ((filter_subset (fun j => ¬ cost S (F j) O ≤ B^2) J).trans hJ)
      (fun j _ _ => mul_nonneg hh (h.cost_nonneg j O)))
    apply sum_le_sum
    intro j hj
    exact h.row ha hap haq hu O (hg j (mem_filter.mp hj).1) j hB
      (le_of_not_ge (mem_filter.mp hj).2)

theorem Flags.flux_bound (h : Flags S F) (hJ : J ⊆ S) (ha : 0 < a) (hap : a ≤ p)
    (haq : a ≤ 1-p) (hu : u ∈ Set.Ioo (0:ℝ) 1) (hB : 0 < B) (hq : 0 ≤ q)
    (hg : ∀ j ∈ J, ∀ O, |G j O| ≤ 1)
    (hd : ∀ j ∈ J, ∀ k O, diff (G j) k O ≤ q * massChange S F k O) :
    (∑ j ∈ J, flux S p (F j) (G j) (1-u^2)) ≤
      (B^2*q / p + 1/(u*a*B)) * avg S p (total S F) := by
  have hp := ha.trans_le hap
  have hh := avg_mono S hp.le (by linarith only [haq,ha])
    (h.point hJ ha hap haq hu hB hq hg hd)
  have he : ∀ f g : Finset E → ℝ, avg S p (fun O => f O + g O) =
      avg S p f + avg S p g := by intros; simp only [avg,mul_add,sum_add_distrib]
  rw [avg_sum S p J (fun j O => ∑ k ∈ S, hit (F j) k O * grad S (bias p (1-u^2) O) (G j) k),
    he,avg_mul,avg_mul, show avg S p (refreshed S F p (1-u^2)) = avg S p (total S F) / p from
    (eq_div_iff hp.ne').mpr (by rw [mul_comm]; exact refreshed_eq S F p (1-u^2))] at hh
  exact hh.trans_eq (by ring)

private theorem factor (ha : 0 < a) (hap : a ≤ p) (haq : a ≤ 1-p)
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (hB : 0 < B) (hbq : B^3*q ≤ 1) :
    2*u*(1-p)*(B^2*q / p + 1/(u*a*B)) ≤ 4/(a*B) := by
  have hp := ha.trans_le hap
  have hp' := ha.trans_le haq
  have hu' := hu.1
  have he : B^2*q / p ≤ 1/(u*a*B) := by
    rw [div_le_div_iff₀ hp (by positivity),one_mul]
    have h₁ := mul_le_mul_of_nonneg_right hbq (mul_nonneg hu'.le ha.le)
    have h₂ := mul_le_of_le_one_left ha.le hu.2.le
    linarith only [h₁,h₂,hap]
  calc
    _ ≤ 2*u*(1-p)*(1/(u*a*B) + 1/(u*a*B)) :=
      mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity)
    _ ≤ 2*u*(1/(u*a*B) + 1/(u*a*B)) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        (sub_le_self _ hp.le)) (by positivity)
    _ = _ := by field_simp; ring

/-- The averaged test may depend on the target location. Only its
oscillation and its response to a single-bit change are needed. -/
theorem Flags.covariance_bound (h : Flags S F) (hJ : J ⊆ S) (ha : 0 < a) (hap : a ≤ p)
    (haq : a ≤ 1-p) (hB : 0 < B) (hq : 0 ≤ q) (hbq : B^3*q ≤ 1)
    (hg : ∀ j ∈ J, ∀ O, |G j O| ≤ 1)
    (hd : ∀ j ∈ J, ∀ k O, diff (G j) k O ≤ q * massChange S F k O) :
    (∑ j ∈ J, (avg S p (fun O => F j O * G j O) - avg S p (F j) * avg S p (G j))) ≤
      4/(a*B) * avg S p (total S F) := by
  obtain ⟨u,hu,he⟩ := covariance S J p F G
  have hh := h.flux_bound hJ ha hap haq hu hB hq hg hd
  have hc : 0 ≤ avg S p (total S F) := by
    rw [← Mask.total S p 0]
    exact avg_mono S (ha.le.trans hap) (by linarith only [haq,ha])
      fun O => sum_nonneg fun j _ => h.cost_nonneg j O
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (mul_nonneg (by norm_num) hu.1.le) (ha.le.trans haq))) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (factor ha hap haq hu hB hbq) hc

end
end RM.Noise
