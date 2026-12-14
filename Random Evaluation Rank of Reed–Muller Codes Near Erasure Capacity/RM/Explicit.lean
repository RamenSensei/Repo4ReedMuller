import RM.Unconditional

/-!
# An explicit sufficient cutoff for erasure recovery

The project proves the all-order critical bound for m ≥ 10^24. Here we
keep that input and replace the existential estimates in RM.Feasible,
RM.Initial and RM.Budget by estimates at the given m. The final reduction
follows RM.recovery_from_mean in RM/Scaling.lean. The private
arithmetic and single-site lemmas are reproduced from the project so this
extension can be checked using the original critical mean bound.
-/

noncomputable section
namespace RM.Explicit

open Finset Pivotal Real

/-- The ceiling is taken in the naturals. Truncation below zero does
not change the maximum with 10^24. The logarithm ratio is log base 2. -/
def cutoff (c : ℝ) : ℕ :=
  max (10^24) ⌈10000000 * (log (1/c) / log 2)⌉₊

private theorem scale_from_cutoff {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : cutoff c ≤ m) :
    1 ≤ c * (N m : ℝ) ^ (1/10000000 : ℝ) := by
  have h := Nat.ceil_le.mp ((le_max_right _ _).trans hm)
  rw [← mul_div_assoc, Real.log_div one_ne_zero hc.ne', Real.log_one,
    div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))] at h
  have hn := N_pos_cast m
  rw [← Real.log_nonneg_iff (by positivity), Real.log_mul hc.ne'
    (Real.rpow_pos_of_pos hn _).ne', Real.log_rpow hn,
    show (N m:ℝ) = (2:ℝ)^m by simp [N], Real.log_pow]
  linarith only [h]

/-- At the given cutoff the exponential tail is below half the gap.
The factor of two is retained even in the distance estimate. -/
private theorem half_gap {m : ℕ} {c : ℝ} (hm : 10^24 ≤ m)
    (hs : 1 ≤ c * (N m:ℝ) ^ (1/10000000:ℝ)) :
    exp (-2*(264/100000:ℝ)^2*m) < (c/2)*(N m:ℝ)^(-(1/50000:ℝ)) := by
  have hn := N_pos_cast m
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  have he : 2 * exp (-2*(264/100000:ℝ)^2*m) <
      (N m:ℝ)^(-(201/10000000:ℝ)) := by
    conv_lhs => lhs; rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [← Real.exp_add, show (N m:ℝ)=(2:ℝ)^m by simp [N],
      Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.exp_lt_exp]
    linarith only [hm',Real.log_two_lt_d9,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α:=ℝ) m)]
  have hh := mul_le_mul_of_nonneg_right hs
    (Real.rpow_nonneg hn.le (-(201/10000000:ℝ)))
  rw [one_mul,mul_assoc,← Real.rpow_add hn,
    show (1/10000000:ℝ) + -(201/10000000:ℝ) = -(1/50000:ℝ) by norm_num] at hh
  linarith only [he,hh]

private theorem feasible {m r : ℕ} {c : ℝ} (hm : 10^24 ≤ m)
    (hs : 1 ≤ c * (N m:ℝ) ^ (1/10000000:ℝ)) (hr : r ≤ m)
    (h : c * (N m:ℝ)^(-(1/50000:ℝ)) ≤ 1 - rate m r) :
    (N m:ℝ)^(49736/100000:ℝ) ≤ (2:ℝ)^(m-r) ∧
    (1-rate m r)/2 * (N m:ℝ)^(-(8/10000000:ℝ)) ≤
      1-rate m (r+44*m/1000000) := by
  have he : exp (-2*(264/100000:ℝ)^2*m) < (1-rate m r)/2 := by
    linarith only [half_gap hm hs,h]
  exact ⟨Feasible.distance hr (by linarith only [he, Real.exp_pos (-2*(264/100000:ℝ)^2*m)]),
    Feasible.raised he⟩

/-- The same power of N suffices for the mark and cost estimates. -/
private theorem growth {m : ℕ} (hm : 10^24 ≤ m) :
    25600000000 ≤ (N m:ℝ)^(1/10000000:ℝ) := by
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  rw [show (N m:ℝ)=(2:ℝ)^m by simp [N],
      Real.rpow_def_of_pos (by positivity), Real.log_pow]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [hm',mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]

private theorem initial_growth {m : ℕ} {c : ℝ} (hm : 10^24 ≤ m)
    (hs : 1 ≤ c * (N m:ℝ) ^ (1/10000000:ℝ)) :
    128 ≤ c * (N m : ℝ) ^ (1/5000000 : ℝ) := by
  have hn := N_pos_cast m
  have h := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hn.le (1/10000000:ℝ))
  rw [one_mul,mul_assoc,← Real.rpow_add hn,
    show (1/10000000:ℝ)+1/10000000=1/5000000 by norm_num] at h
  linarith only [growth hm,h]

private theorem reserve {m : ℕ} {c : ℝ} (hm : 10^24 ≤ m)
    (hs : 1 ≤ c * (N m:ℝ) ^ (1/10000000:ℝ)) :
    1000000 ≤ c^2/25600 * (N m:ℝ)^(1/500000:ℝ) := by
  have hn := N_pos_cast m
  have h₁ : (1:ℝ) ≤ N m := by
    rw [show (N m:ℝ)=(2:ℝ)^m by simp [N]]
    exact one_le_pow₀ (by norm_num)
  have hg := (growth hm).trans (Real.rpow_le_rpow_of_exponent_le h₁
    (by norm_num : (1/10000000:ℝ) ≤ 18/10000000))
  have hs' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hs 2
  rw [one_pow,mul_pow,← Real.rpow_mul_natCast hn.le] at hs'
  have h := mul_le_mul_of_nonneg_right hs' (Real.rpow_nonneg hn.le (18/10000000:ℝ))
  rw [one_mul,mul_assoc,← Real.rpow_add hn,
    show (1/10000000:ℝ)*(↑(2:ℕ):ℝ)+18/10000000=1/500000 by norm_num] at h
  linarith only [hg,h]

/- From RM/Budget.lean, with the explicit reserve above. -/
private theorem combined_cost {c n : ℝ} (hn : 0 < n) (x : ℝ) :
    n^x * (c * n^(-(1/50000:ℝ))/4)^2 / 1600 =
    c^2/25600 * n^(x-1/25000) := by
  rw [div_pow, mul_pow, ← Real.rpow_mul_natCast hn.le]
  push_cast
  rw [show -(1/50000:ℝ)*2 = -(1/25000:ℝ) by norm_num,
      sub_eq_add_neg,Real.rpow_add hn]
  ring

private theorem cost_lower {c n : ℝ} (hn : 1 ≤ n)
    (h : 1000000 ≤ c^2/25600*n^(1/500000:ℝ))
    {x y : ℝ} (hxy : y+1/500000 ≤ x-1/25000) :
    1000000 * n^y ≤ n^x * (c*n^(-(1/50000:ℝ))/4)^2 / 1600 := by
  have hn' := zero_lt_one.trans_le hn
  rw [combined_cost hn']
  apply le_trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn'.le _))
  rw [mul_assoc, ← Real.rpow_add hn']
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)

private theorem log_budget {n : ℝ} (hn : 1 ≤ n) :
    log n + log 2 ≤ 1000000*n^(1/500000:ℝ) := by
  have hn' := zero_lt_one.trans_le hn
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn' (1/500000))
  rw [Real.log_rpow hn'] at h
  linarith only [h, Real.log_two_lt_d9, Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/500000)]

private theorem ticks_power (m : ℕ) :
    (N m:ℝ)^(44/1000000:ℝ) ≤ (2:ℝ)^(44*m/1000000+1) := by
  rw [show (N m:ℝ)=(2:ℝ)^m by simp [N],
      ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast]
  have h : 44*m ≤ (44*m/1000000+1)*1000000 := by omega
  have h' : (44:ℝ)*m ≤ ((44*m/1000000+1:ℕ):ℝ)*1000000 := by exact_mod_cast h
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h'])

private theorem small_marks {c n w : ℝ} (hn : 1 ≤ n)
    (h : 1000000 ≤ c^2/25600*n^(1/500000:ℝ))
    (hw : n^(44/1000000:ℝ) ≤ w) :
    n * exp (-w*(c*n^(-(1/50000:ℝ))/4)^2 / 1600) ≤ 1/2 := by
  let v := c*n^(-(1/50000:ℝ))/4
  have hh := cost_lower hn h
    (by norm_num : (1/500000:ℝ)+1/500000 ≤ 44/1000000-1/25000)
  have he : log n + log 2 ≤ w*v^2 / 1600 :=
    (log_budget hn).trans (hh.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw (sq_nonneg v)) (by norm_num)))
  have hn' := zero_lt_one.trans_le hn
  change n * exp (-w*v^2 / 1600) ≤ 1/2
  conv_lhs => lhs; rw [← Real.exp_log hn']
  conv_rhs => rw [one_div, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_neg]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [he]

private theorem small_block {c n : ℝ} (hn : 1 ≤ n)
    (h : 1000000 ≤ c^2/25600*n^(1/500000:ℝ)) :
    2 * exp (-(n^(49736/100000:ℝ))*(c*n^(-(1/50000:ℝ))/4)^2 / 1600)
       ≤ exp (-(n^(4973/10000:ℝ))) := by
  have hh := cost_lower hn h
    (by norm_num : (4973/10000:ℝ)+1/500000 ≤ 49736/100000-1/25000)
  conv_lhs => lhs; rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hh, Real.log_two_lt_d9,
    Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 4973/10000)]

private theorem large_slack {c n : ℝ} (hn : 1 ≤ n)
    (h : 1000000 ≤ c^2/25600*n^(1/500000:ℝ)) :
    n/2 ≤ (n*(c*n^(-(1/50000:ℝ))/4))^2 := by
  have hh := cost_lower hn h
    (by norm_num : (1:ℝ)+1/500000 ≤ 2-1/25000)
  rw [Real.rpow_one, Real.rpow_two] at hh
  rw [mul_pow]
  linarith only [hh,hn]

private theorem budget {m : ℕ} {c : ℝ} (hm : 10^24 ≤ m)
    (hs : 1 ≤ c * (N m:ℝ) ^ (1/10000000:ℝ)) :
    let n := (N m:ℝ)
    let v := c * n ^ (-(1/50000:ℝ)) / 4
    (n * Real.exp (-(2:ℝ)^(44*m/1000000+1) * v^2 / 1600) ≤ 1/2 ∧
     2 * Real.exp (-(n^(49736/100000:ℝ)) * v^2 / 1600) ≤ Real.exp (-(n^(4973/10000:ℝ))) ∧
     n / 2 ≤ (n * v)^2) := by
  have hn : (1:ℝ) ≤ N m := by
    rw [show (N m:ℝ)=(2:ℝ)^m by simp [N]]
    exact one_le_pow₀ (by norm_num)
  exact ⟨small_marks hn (reserve hm hs) (ticks_power m), small_block hn (reserve hm hs),
    large_slack hn (reserve hm hs)⟩

/- From RM/Initial.lean, using the explicit feasible-order and growth bounds. -/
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

private theorem initial {m r : ℕ} {c : ℝ} (hc : 0 < c) (hm : 10^24 ≤ m)
    (hs : 1 ≤ c * (N m:ℝ) ^ (1/10000000:ℝ)) (hr : r ≤ m) :
    Square m r →
    c * (N m:ℝ)^(-(1/50000:ℝ)) ≤ 1 - rate m r →
    ∀ i, iid (rate m r + c * (N m:ℝ)^(-(1/50000:ℝ)) / 4)
      (marked m r (44*m/1000000) i) ≤ 1/2 := by
  intro hcmp hgap i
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
    (feasible hm hs hr hgap).2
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
  have h3 := initial_size hn hq.le (initial_growth hm hs)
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

/-- For any order, the critical mean bound implies both sampling
guarantees with the explicit cutoff. -/
theorem recovery_from_mean {m r : ℕ} {c : ℝ} (hc : 0 < c) (hm : 10^24 ≤ m)
    (hs : 1 ≤ c * (N m:ℝ) ^ (1/10000000:ℝ)) (hr : r ≤ m)
    (hcmp : Square m r) : AtOrder m r c := by
  have hn := N_pos_cast m
  have hr0 := (rate_mem m r).1
  let v := gapSize m c / 4
  let p₁ := rate m r + v
  let p₂ := p₁ + v
  let p₃ := p₂ + v
  have hv : 0 < v := by unfold v gapSize; positivity
  have he : gapSize m c = 4*v := by unfold v; ring
  have he3 : p₃ = rate m r + 3*v := by unfold p₃ p₂ p₁; ring
  have hp₁ : 0 ≤ p₁ := add_nonneg hr0 hv.le
  have hp₂ : 0 ≤ p₂ := add_nonneg hp₁ hv.le
  have hp₃ : 0 ≤ p₃ := add_nonneg hp₂ hv.le
  obtain ⟨hmk,hbl,hvar⟩ := budget hm hs
  have tail : ∀ q : ℝ, p₃ ≤ q → q ≤ 1 → gapSize m c ≤ 1 - rate m r →
      2 * iid q (fail m r) ≤ errorBound m := by
    intro q hq hq' hg
    have hmark := initial hc hm hs hr hcmp hg
    have hdist := (feasible hm hs hr hg).1
    have hb : iid p₂ (fail m r) ≤ 1/2 :=
      (mark_to_block threshold hp₁ hv.le (by change p₂ ≤ 1; unfold p₃ at hq; linarith) hmark).trans hmk
    have ht := block_tail threshold hp₂ hv.le hq hq' hb
    refine le_trans (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) ?_
    apply le_trans _ hbl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    change -(2:ℝ)^(m-r)*v^2/1600 ≤ -((N m:ℝ)^(49736/100000:ℝ))*v^2/1600
    linarith only [mul_le_mul_of_nonneg_right hdist (sq_nonneg v)]
  obtain ⟨ha,hb⟩ := means hcmp
  refine ⟨ha,hb,?_,?_⟩
  · intro p hp hp'
    have h := tail p (by linarith only [hp,he3,he,hv]) hp' (by linarith only [hp,hp'])
    have hpos : 0 < errorBound m := exp_pos _
    linarith only [h,hpos]
  · intro k hk hk'
    have hg := feasible_count hk hk'
    have hp : p₃ ≤ 1 := by linarith only [he,he3,hg,hv]
    have hs : (N m:ℝ)*v ≤ (k:ℝ)-N m*p₃ := by
      have hh := count_slack hk
      rw [he] at hh
      rw [he3]
      linarith only [hh]
    have hd : (N m:ℝ) * p₃ < k := by linarith only [hs,mul_pos hn hv]
    have hvar' : 2 * ((N m:ℝ)*p₃*(1-p₃)) ≤ ((k:ℝ)-N m*p₃)^2 := by
      apply le_trans _ (pow_le_pow_left₀ (mul_pos hn hv).le hs 2)
      change (N m:ℝ)/2 ≤ ((N m:ℝ)*v)^2 at hvar
      linarith only [hvar, mul_nonneg hn.le (sq_nonneg (p₃-1/2))]
    exact (transfer_event (k:=k) (by rwa [card_point]) hp₃ hp
      (ind_nonneg (bad m r)) (fail_anti m r)
      (by rwa [card_point]) (by rwa [card_point])).trans (tail p₃ le_rfl hp hg)

/-- The power formulation also permits c to vary with m. -/
theorem power_bound {m r : ℕ} {c : ℝ} (hm : 10^24 ≤ m)
    (hs : 1 ≤ c * (N m:ℝ) ^ (1/10000000:ℝ)) (hr : r ≤ m) : paper m r c := by
  have hc : 0 < c := pos_of_mul_pos_left (zero_lt_one.trans_le hs)
    (Real.rpow_nonneg (N_pos_cast m).le _)
  exact (paper_iff m r c).mpr (recovery_from_mean hc hm hs hr (square_all hm r))

/-- The four conclusions of RM.paper at the explicit logarithmic threshold. -/
theorem main_theorem (c : ℝ) (hc : 0 < c) (m : ℕ) (hm : cutoff c ≤ m)
    (r : ℕ) (hr : r ≤ m) : paper m r c :=
  power_bound ((le_max_left _ _).trans hm) (scale_from_cutoff hc hm) hr

end RM.Explicit
