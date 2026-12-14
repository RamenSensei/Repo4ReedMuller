import RM.TransitiveShift
import RM.TransitiveMarks

/-!
For the smaller of the two dual rates, the retained binomial mass
forces a margin in one of the two mark bounds. This gives a direct
critical estimate. When the rate is even smaller than the cutoff,
a single estimate at half the sampling density suffices.
-/
namespace RM.Transitive
open Iso Pivotal Real Finset
noncomputable section

variable {m r t : ℕ} {a B c : ℝ}

theorem rate_one (hr : m ≤ r) : rate m r = 1 := by
  have he : K m r = N m := by
    unfold K Index
    rw [Fintype.card_subtype]
    have hi (I : Point m) : I.card ≤ r := by
      have hh := card_le_univ I
      rw [Fintype.card_fin] at hh
      exact hh.trans hr
    rw [filter_true_of_mem (fun I _ => hi I),card_univ,card_point]
  rw [rate,he,div_self (N_pos_cast _).ne']

theorem order_lt (h : rate m r < 1) : r < m :=
  lt_of_not_ge (fun hr => h.ne (rate_one hr))

theorem rate_lower (m r : ℕ) : 1 ≤ (N m:ℝ) * rate m r := by
  rw [N_mul_rate]
  have h : Nonempty (Index m r) := ⟨⟨∅,by simp⟩⟩
  exact_mod_cast (show 1 ≤ K m r from Fintype.card_pos)

theorem Window.degree (w : Window m a t B) (ha : a ≤ 1/2) (h : rate m r ≤ a) :
    r+t < m := by
  have h0 : 0 < 1 - rate m r - a/100 := by linarith only [h,ha]
  exact order_lt (sub_pos.mp ((mul_pos h0 w.positive).trans_le (w.shifted r)))

theorem Window.raised (w : Window m a t B) (hr : r+t < m) :
    (rate m (r+t) - a/100) * B ≤ rate m r := by
  have hh := w.shifted (m-1-(r+t))
  rwa [dual_rate hr,show m-1-(r+t)+t = m-1-r by omega,
    dual_rate (show r < m by omega), sub_sub_cancel, sub_sub_cancel] at hh

private theorem slack {p u l : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hb : 0 < B) (hb' : B ≤ 1) (hs : 6/5*p ≤ B^2)
    (hu : (u - p/100) * B ≤ p) (hl : (p - p/100) * B ≤ l) :
    p*(1-p) < (1-p/100)*(p*(1-u)+(1-p)*l) := by
  have hq : 0 ≤ 1-p := by linarith only [hp']
  have hb2 : B^2 ≤ B := by linarith only [mul_le_mul_of_nonneg_left hb' hb.le]
  have hm : p*(1-p) + p^2/10 ≤ p*(1-u)+(1-p)*l := by
    apply le_of_mul_le_mul_right _ hb
    linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hq hb.le),
      mul_le_mul_of_nonneg_right hu hp.le, mul_le_mul_of_nonneg_right hs hp.le,
      mul_le_mul_of_nonneg_right hb2 (sq_nonneg p), mul_le_mul_of_nonneg_right hb' (sq_nonneg p),
      sq_nonneg p]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 1-p/100 by linarith only [hp']))
  linarith only [pow_pos hp 2,pow_pos hp 3]

theorem Window.orientation (w : Window m a t B) (ha : 0 < a) (ha' : a ≤ 1/2)
    (hr : rate m r = a) :
    (∀ i, iid a (marked m r t i) ≤ 1-a/100) ∨
    (∀ i, iid (1-a) (marked m (m-1-r) t i) ≤ 1-a/100) := by
  have h := w.degree ha' hr.le
  have hs := w.raised h
  have hu := w.shifted (m-1-r)
  rw [dual_rate (show r < m by omega), sub_sub_cancel, hr] at hu
  rw [hr] at hs
  have hd : m-1-r+t < m := order_lt (sub_pos.mp (lt_of_lt_of_le
    (mul_pos (by linarith only [ha]) w.positive) hu))
  exact mark_either h hd ha (by linarith only [ha'])
    (slack ha ha' w.positive w.bounded w.square hs hu)

theorem mass_error (hm : 5*10^23 ≤ m) :
    (N m:ℝ)^2 * exp (-4 * (m:ℝ)^2) ≤ 1/10000000 := by
  have hm' : 5*(10:ℝ)^23 ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hN : (N m:ℝ) = (2:ℝ)^m := by simp [N]
  rw [hN]
  conv_lhs => lhs; lhs; lhs; rw [← exp_log (by norm_num : (0:ℝ)<2)]
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_log (by norm_num :
    (0:ℝ) < 1/10000000), exp_le_exp, one_div, log_inv]
  push_cast
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000000),
    mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hm0,hm',mul_le_mul_of_nonneg_right hm' hm0]

theorem Window.mean_at (w : Window m a t B) (hm : 5*10^23 ≤ m) (ha : 0 < a)
    (hr : r < m) (h : rate m r + a ≤ 1)
    (hg : ∀ i, iid (rate m r) (marked m r t i) ≤ 1-a/100) :
    iid (rate m r) (mean m r) ≤ 1/10000000 + (N m:ℝ) * (a/10000000) := by
  have hΔ : 0 ≤ discardShift m t := by unfold discardShift; positivity
  have hh : rate m r + discardShift m t ≤ 1 := by linarith only [h,ha,w.small]
  have hp := (rate_mem m r).1
  have hh' := (mean_of_mark hp hh (by positivity) w.logs hg).trans (mass_error hm)
  have hc := mean_lipschitz hr hp (le_add_of_nonneg_right hΔ) hh
  rw [add_sub_cancel_left] at hc
  exact hc.trans (add_le_add hh' (mul_le_mul_of_nonneg_left w.small (N_pos_cast _).le))

theorem critical (hm : 5*10^23 ≤ m) (ha : minTail m ≤ rate m r)
    (ha' : rate m r ≤ 1/2) :
    iid (rate m r) (mean m r) ≤ 1/10000000 + (N m:ℝ) * (rate m r/10000000) := by
  obtain ⟨t,B,w⟩ := window hm ha ha'
  have ha0 : 0 < rate m r := (exp_pos _).trans_le ha
  have hr := order_lt (show rate m r < 1 by linarith only [ha'])
  rcases w.orientation ha0 ha' rfl with h | h
  · exact w.mean_at hm ha0 hr (by linarith only [ha']) h
  · rw [critical_duality hr]
    exact w.mean_at hm ha0 (by omega) (by rw [dual_rate hr]; linarith only)
      (by rw [dual_rate hr]; exact h)

theorem tail_small (hm : 5*10^23 ≤ m) : minTail m ≤ 1/100 := by
  have hm' : 5*(10:ℝ)^23 ≤ m := by exact_mod_cast hm
  rw [minTail, ← exp_log (by norm_num : (0:ℝ)<1/100), exp_le_exp, one_div, log_inv]
  linarith only [hm', log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]

private theorem raised_small (w : Window m a t B) (ha : 0 < a) (ha' : a ≤ 1/100)
    (h : rate m r ≤ a) : rate m (r+t) ≤ 1/2 := by
  have hh := w.raised (w.degree (by linarith only [ha']) h)
  have he : 5*a ≤ B := by
    by_contra! hno
    linarith only [pow_le_pow_left₀ w.positive.le hno.le 2,
      mul_le_mul_of_nonneg_right ha' ha.le,w.square,ha]
  apply le_of_mul_le_mul_right _ w.positive
  linarith only [hh,h,he,mul_le_mul_of_nonneg_left w.bounded ha.le,ha]

private theorem tiny_mark (w : Window m a t B) (ha : 0 < a) (ha' : a ≤ 1/100)
    (h : rate m r ≤ a) (hc : 10*a ≤ c) (hc' : c ≤ 1) (i : Point m) :
    iid (c/2) (marked m r t i) ≤ 1-a/100 := by
  have hd := w.degree (by linarith only [ha']) h
  have hu := raised_small w ha ha' h
  have hk : (N m:ℝ) * (1 - rate m (r+t)) = K m (m-1-(r+t)) := by
    rw [← dual_rate hd, N_mul_rate]
  have hN := N_pos_cast m
  have hcrit : iid (rate m r) (mean m r) ≤ (N m:ℝ)*a := by
    apply (critical_trivial m r).trans
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans h) hN.le
  let v := c/2 - rate m r
  have hv : 4*a ≤ v := by unfold v; linarith only [h,hc]
  have hv0 : 0 ≤ v := by linarith only [ha,hv]
  have he : rate m r + v = c/2 := by unfold v; ring
  have hb := mark_bound_rate hd hv0 (by rw [he]; linarith only [hc']) i
  rw [he, ← hk] at hb
  have h0 := mean_nonneg m r (rate_mem m r).1 (rate_mem m r).2
  have h1 := mul_nonneg (show 0 ≤ c by linarith only [hc,ha]) h0
  have hb' : (v * ((N m:ℝ) * (1-rate m (r+t)))) * iid (c/2) (marked m r t i)
      ≤ (N m:ℝ)*a := by
    apply hb.trans
    linarith only [hcrit,h1]
  have hl : (N m:ℝ)*a*2 ≤ v * ((N m:ℝ) * (1-rate m (r+t))) := by
    have hh := mul_le_mul hv (show 1/2 ≤ 1-rate m (r+t) by linarith only [hu])
      (by norm_num) hv0
    linarith only [mul_le_mul_of_nonneg_left hh hN.le]
  have hpos : 0 < (N m:ℝ)*a := mul_pos hN ha
  have hg : iid (c/2) (marked m r t i) ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < v * ((N m:ℝ) * (1-rate m (r+t))) by
      linarith only [hl,hpos])
    linarith only [hb',hl]
  linarith only [hg,ha']

theorem tiny (hm : 5*10^23 ≤ m) (hr : rate m r ≤ minTail m)
    (hc : 10*minTail m ≤ c) (hc' : c ≤ 1) :
    iid c (mean m r) ≤ 1/10000000 := by
  have ha := tail_small hm
  have ha0 : 0 < minTail m := exp_pos _
  obtain ⟨t,B,w⟩ := window hm (le_refl (minTail m)) (by linarith only [ha])
  have hh := tiny_mark w ha0 ha hr hc hc'
  have hc0 : 0 ≤ c/2 := by linarith only [ha0,hc]
  have hd : c/2 + discardShift m t ≤ c := by linarith only [w.small,hc,ha0]
  have hd0 : 0 ≤ c/2 + discardShift m t := by unfold discardShift; positivity
  exact (mean_decreases m r hd0 hd hc').trans
    ((mean_of_mark hc0 (hd.trans hc') (by positivity) w.logs hh).trans (mass_error hm))

end
end RM.Transitive
