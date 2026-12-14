import RM

/-! Asymptotic reading for arbitrary sequences of orders and channel parameters.
The failure probability is written as a sum over erasure masks. -/
namespace Limits
open Filter RM RM.ExternalAudit
noncomputable section

theorem er_nonneg (m r : ℕ) {η : ℝ} (hp : 0 ≤ η) (hq : η ≤ 1) : 0 ≤ er m r η := by
  apply Finset.sum_nonneg
  intro S _
  apply mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hq) _))
  unfold lack
  split <;> norm_num

theorem bound_zero {f : ℕ → ℝ} (h : ∀ᶠ m in atTop, 0 ≤ f m ∧ f m ≤ errorBound m) :
    Tendsto f atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit_error
    (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)

theorem conjecture14 (r : ℕ → ℕ) (e η : ℕ → ℝ)
    (h : ∀ᶠ m in atTop, rate m (r m) ≤ 1-e m ∧ 0 ≤ η m ∧
      η m < e m - (N m:ℝ)^(-(1/50000:ℝ))) :
    Tendsto (fun m => er m (r m) (η m)) atTop (nhds 0) := by
  obtain ⟨t,ht⟩ := erasure14
  apply bound_zero
  filter_upwards [h,eventually_ge_atTop t] with m hh hm
  obtain ⟨hr,hp,hg⟩ := hh
  have hd := Real.rpow_pos_of_pos (N_pos_cast m) (-(1/50000:ℝ))
  have hl := RM.Transitive.order_lt (show rate m (r m) < 1 by linarith only [hr,hp,hg,hd])
  have hq : η m ≤ 1 := by linarith only [hr,hg,hd,(rate_mem m (r m)).1]
  exact ⟨er_nonneg _ _ hp hq, ht m hm (r m) hl.le _ _ hr hp hg⟩

theorem conjecture16 (r : ℕ → ℕ) (e η : ℕ → ℝ)
    (h : ∀ᶠ m in atTop, rate m (r m) ≤ 1-e m ∧
      (N m:ℝ)^(-(1/50000:ℝ)) < e m ∧ e m < 1/2 ∧ 0 ≤ η m ∧ η m < e m^2) :
    Tendsto (fun m => er m (r m) (η m)) atTop (nhds 0) := by
  obtain ⟨t,ht⟩ := erasure16
  apply bound_zero
  filter_upwards [h,eventually_ge_atTop t] with m hh hm
  obtain ⟨hr,he,hu,hp,hg⟩ := hh
  have hd := (Real.rpow_pos_of_pos (N_pos_cast m) _).trans he
  have hl := RM.Transitive.order_lt (show rate m (r m) < 1 by linarith only [hr,hd])
  have hq : η m ≤ 1 := by linarith only [hg,hu,mul_lt_mul_of_pos_left hu hd]
  exact ⟨er_nonneg _ _ hp hq,ht m hm (r m) hl.le _ _ hr he hu hp hg⟩

def count (m r : ℕ) := K m r + ⌈(N m:ℝ)^(1-1/50000:ℝ)⌉₊

theorem remark15 (r : ℕ → ℕ)
    (h : ∀ᶠ m in atTop, r m ≤ m ∧ count m (r m) ≤ N m) :
    Tendsto (fun m => fixed (count m (r m)) (lack (m:=m) (r m))) atTop (nhds 0) := by
  obtain ⟨t,ht⟩ := RM.remark15_proved
  apply bound_zero
  filter_upwards [h,eventually_ge_atTop t] with m hh hm
  rw [lack_eq]
  exact ⟨fixed_nonneg (ind_nonneg _),ht m hm (r m) hh.1 hh.2⟩

end
end Limits

#print axioms Limits.conjecture14
#print axioms Limits.conjecture16
#print axioms Limits.remark15
/-! The cutoff in Corollary 1, using the explicit form of Theorem 1.
The notation er sums over erased sets rather than observed sets. -/
namespace Limits
open RM RM.ExternalAudit
noncomputable section

private theorem unit_cutoff : RM.Explicit.cutoff 1 ≤ 10^24 := by
  apply max_le le_rfl
  rw [Nat.ceil_le]
  norm_num

private theorem half_cutoff : RM.Explicit.cutoff (1/2) ≤ 10^24 := by
  apply max_le le_rfl
  rw [Nat.ceil_le, show 1 / (1 / 2 : ℝ) = 2 by norm_num,
      div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  norm_num

theorem finite14 {m r : ℕ} (hm : 10^24 ≤ m) (hr : r ≤ m) (e η : ℝ)
    (he : rate m r ≤ 1 - e) (hp : 0 ≤ η)
    (hg : η < e - (N m:ℝ)^(-(1/50000:ℝ))) :
    er m r η ≤ errorBound m := by
  have h := (paper_iff m r 1).mp
    (RM.Explicit.main_theorem 1 zero_lt_one m (unit_cutoff.trans hm) r hr)
  have hc : bec m r η ≤ errorBound m := by
    refine h.2.2.1 (1-η) ?_ (by linarith)
    unfold gapSize
    linarith
  rw [RM.erasures, ← lack_eq] at hc
  exact hc

theorem finite15 {m r : ℕ} (hm : 10^24 ≤ m) (hr : r ≤ m)
    (hk : count m r ≤ N m) :
    fixed (count m r) (lack (m:=m) r) ≤ errorBound m := by
  have h := (paper_iff m r 1).mp
    (RM.Explicit.main_theorem 1 zero_lt_one m (unit_cutoff.trans hm) r hr)
  have he : (fun O : Finset (Point m) =>
      ∃ a : Message m r, a ≠ 0 ∧ ∀ x ∈ O, eval a x = 0) = bad m r :=
    funext fun O => propext (ambiguity r O).symm
  rw [lack_eq, he]
  refine h.2.2.2 _ ?_ hk
  unfold count gapSize
  rw [one_mul,sub_eq_add_neg,Real.rpow_add (N_pos_cast m),Real.rpow_one]

theorem finite16 {m r : ℕ} (hm : 10^24 ≤ m) (hr : r ≤ m) (e η : ℝ)
    (he : rate m r ≤ 1 - e) (hl : (N m:ℝ)^(-(1/50000:ℝ)) < e) (hu : e < 1/2)
    (hp : 0 ≤ η) (hg : η < e^2) :
    er m r η ≤ errorBound m := by
  have h := (paper_iff m r (1/2)).mp
    (RM.Explicit.main_theorem (1/2) (by norm_num) m (half_cutoff.trans hm) r hr)
  have hc : bec m r η ≤ errorBound m := by
    refine h.2.2.1 (1-η) ?_ (by linarith)
    have hpos := (Real.rpow_pos_of_pos (N_pos_cast m) _).trans hl
    unfold gapSize
    linarith only [he,hl,hg,mul_lt_mul_of_pos_left hu hpos]
  rw [RM.erasures, ← lack_eq] at hc
  exact hc

end
end Limits

#print axioms Limits.finite14
#print axioms Limits.finite15
#print axioms Limits.finite16
