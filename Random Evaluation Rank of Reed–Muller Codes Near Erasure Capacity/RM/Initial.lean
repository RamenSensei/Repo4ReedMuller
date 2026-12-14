import RM.MarkBound
import RM.Recovery
import RM.Feasible

/-!
The critical mean bound and the feasible-order estimate make every raised-code
mark unlikely at the first increase in observation probability. The estimates
below are uniform in the order, including for rates tending to one.
-/
namespace RM
open Finset Pivotal Real Filter
noncomputable section

private theorem rate_full_of_le {m r : ℕ} (h : m ≤ r) : rate m r = 1 := by
  have he : K m r = N m := by
    unfold K Index
    rw [Fintype.card_subtype]
    have hi : ∀ I : Point m, I.card ≤ r := by
      intro I
      have hh := card_le_univ I
      rw [Fintype.card_fin] at hh
      exact hh.trans h
    rw [filter_true_of_mem (fun I _ => hi I),card_univ,card_point]
  rw [rate,he,div_self (N_pos_cast _).ne']

private theorem dual_dimension {m r : ℕ} (h : r < m) :
    (K m (m-1-r) : ℝ) = N m * (1-rate m r) := by
  have hh : (K m r : ℝ) + K m (m-1-r) = N m := by exact_mod_cast k_dual h
  rw [mul_sub,mul_one,N_mul_rate]
  linarith only [hh]

private theorem initial_growth (c : ℝ) (hc : 0 < c) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    128 ≤ c * (N m : ℝ) ^ (1/5000000 : ℝ) := by
  have hg : Tendsto (fun m : ℕ => ((2 : ℝ) ^ (1/5000000 : ℝ))^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) (by norm_num))
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (hg.eventually (eventually_ge_atTop (128/c)))
  refine ⟨m₀,fun m hm => ?_⟩
  have he : (N m : ℝ) ^ (1/5000000 : ℝ) = ((2 : ℝ) ^ (1/5000000 : ℝ))^m := by
    rw [show (N m : ℝ) = (2:ℝ)^m by simp [N],
        ← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
  rw [he,mul_comm]
  exact (div_le_iff₀ hc).mp (hm₀ m hm)


private theorem initial_size {n q c : ℝ} (hn : 0 < n) (hq : 0 ≤ q)
    (hg : 128 ≤ c * n ^ (1/5000000 : ℝ)) :
    q * (8 * n ^ (1-21/1000000 : ℝ)) ≤
      c * n ^ (-(1/50000 : ℝ)) / 4 * (n * (q/2 * n ^ (-(8/10000000 : ℝ)))) * (1/2) := by
  have he : n ^ (1/5000000 : ℝ) * n ^ (1-21/1000000 : ℝ) =
      n ^ (-(1/50000 : ℝ)) * n * n ^ (-(8/10000000 : ℝ)) := by
    calc
      _ = n ^ (-(1/50000 : ℝ) + 1 + -(8/10000000 : ℝ)) := by
        rw [← Real.rpow_add hn]
        congr 1
        norm_num
      _ = _ := by rw [Real.rpow_add hn,Real.rpow_add hn,Real.rpow_one]
  calc
    _ = 128 * (q * n ^ (1-21/1000000 : ℝ) / 16) := by ring
    _ ≤ c * n ^ (1/5000000 : ℝ) * (q * n ^ (1-21/1000000 : ℝ) / 16) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ = c * q / 16 * (n ^ (1/5000000 : ℝ) * n ^ (1-21/1000000 : ℝ)) := by ring
    _ = _ := by rw [he]; ring

/-- The single critical mean estimate used in the recovery step. -/
def Square (m r : ℕ) : Prop :=
  iid (rate m r) (mean m r) ≤ 8 * (N m : ℝ) ^ (1 - 21 / 1000000 : ℝ)

/-- Uniform per-coordinate bound at p₁ = R + ε/4 from the critical mean. -/
theorem initial (c : ℝ) (hc : 0 < c) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m,
    Square m r →
    c * (N m:ℝ)^(-(1/50000:ℝ)) ≤ 1 - rate m r →
    ∀ i, iid (rate m r + c * (N m:ℝ)^(-(1/50000:ℝ)) / 4)
      (marked m r (44*m/1000000) i) ≤ 1/2 := by
  obtain ⟨m₁,hm₁⟩ := Feasible.feasible c hc
  obtain ⟨m₂,hm₂⟩ := initial_growth c hc
  refine ⟨max m₁ m₂,fun m hm r hr hcmp hgap i => ?_⟩
  let t := 44*m/1000000
  let v := c * (N m : ℝ) ^ (-(1/50000 : ℝ)) / 4
  let q := 1 - rate m r
  have hn := N_pos_cast m
  have hv : 0 < v := by unfold v; positivity
  have hq : 0 < q := by
    change 0 < 1-rate m r
    exact lt_of_lt_of_le (by positivity) hgap
  have hp : rate m r + v ≤ 1 := by unfold v; linarith only [hgap,hq]
  have hfeas : q/2 * (N m : ℝ) ^ (-(8/10000000 : ℝ)) ≤ 1-rate m (r+t) :=
    (hm₁ m (le_trans (le_max_left _ _) hm) r hr hgap).2
  have hp' : 0 < 1-rate m (r+t) := lt_of_lt_of_le (by positivity) hfeas
  have hrt : r+t < m := by
    by_contra! h
    rw [rate_full_of_le h,sub_self] at hp'
    exact lt_irrefl _ hp'
  have hk : 0 < (K m (m-1-(r+t)) : ℝ) := by
    rw [dual_dimension hrt]
    exact mul_pos hn hp'
  have h1 := mark_bound_rate hrt hv.le hp i
  have h2 := hcmp
  unfold Square at h2
  have h3 := initial_size hn hq.le (hm₂ m (le_trans (le_max_right _ _) hm))
  apply le_of_mul_le_mul_left _ (mul_pos hv hk)
  refine h1.trans ?_
  calc
    _ ≤ q * (8 * (N m : ℝ) ^ (1-21/1000000 : ℝ)) :=
      mul_le_mul (sub_le_sub_left (le_add_of_nonneg_right hv.le) _) h2
        (sum_nonneg fun O _ => mul_nonneg
          (mass_nonneg (rate_mem m r).1 (rate_mem m r).2 O) (Nat.cast_nonneg _)) hq.le
    _ ≤ _ := h3.trans (by
      rw [dual_dimension hrt]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfeas hn.le) hv.le) (by norm_num))

end
end RM

