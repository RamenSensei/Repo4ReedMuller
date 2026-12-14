import RM.Classes
import RM.Fiber
import RM.ContactSelect
import RM.Hybrid
import RM.Transitive

namespace RM.History
open Finset Noise Support Dependency Real
noncomputable section
variable {m r : ℕ}

def rootSize (m r : ℕ) := (2:ℝ)^((cellBits m r:ℝ)/3)

theorem root_pos (m r : ℕ) : 0 < rootSize m r := by unfold rootSize; positivity

theorem root_eq (m r : ℕ) : (rootSize m r)^3 * (1/(N (cellBits m r):ℝ)) ≤ 1 := by
  unfold rootSize
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0),Real.rpow_natCast]
  simp [N]

theorem root_le (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    16*(M m r)^2 ≤ balance m r * rootSize m r := by
  have hd := (depth_bounds hb).1
  have h := Nat.lt_floor_add_one (((28/1000000 : ℝ) * m + 5 * depth m r) / 2)
  have he : (28/1000000 : ℝ) * m + 5 * depth m r - 2 ≤ labelBits m r := by
    unfold labelBits
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h]
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  have ha : 0 < balance m r := (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le hb
  have ha' : balance m r = (2:ℝ)^(-depth m r) := by
    rw [Real.rpow_def_of_pos (by norm_num),depth,← neg_div,neg_neg,
      mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',exp_log ha]
  rw [ha',rootSize,cellBits,Nat.cast_mul,Nat.cast_ofNat,
    show M m r = (2:ℝ)^(labelBits m r:ℝ) by simp [M],
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (16:ℝ) = 2^(4:ℝ) by norm_num,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [he,hm',hd]

theorem error_budget (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) (i : ℕ) :
    16*M m r ≤ balance m r * rootSize m r * width m r * τ m r i := by
  have hM : 0 < M m r := by unfold M; positivity
  have ha : 0 < balance m r := (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le hb
  have hw : 1 ≤ M m r * width m r * τ m r i := by
    exact (Real.one_le_rpow (by norm_num) (by positivity)).trans (tau_scale (by omega) hb i)
  apply le_of_mul_le_mul_left _ hM
  have h := (root_le hm hb).trans (le_mul_of_one_le_right
    (mul_pos ha (root_pos m r)).le hw)
  linarith only [h]

private theorem total_aux {n p s d w w₀ : ℝ} (hn : 0 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hs : 0 < s) (hw₀ : 0 < w₀) (hw : w₀ ≤ w) (h1 : w₀ ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ s*(1-s)/w) :
    p*(n*(s+p*d)) ≤ n*(2*s/w₀) := by
  have hh : d ≤ s/w₀ := hd.2.trans
    ((div_le_div_of_nonneg_right (mul_le_of_le_one_right hs.le (sub_le_self _ hs.le))
      (hw₀.le.trans hw)).trans (div_le_div_of_nonneg_left hs.le hw₀ hw))
  have hs' : s ≤ s/w₀ := (le_div_iff₀ hw₀).mpr (mul_le_of_le_one_right hs.le h1)
  have hp' : p*d ≤ d := mul_le_of_le_one_left hd.1 hp.2
  exact (mul_le_of_le_one_left (mul_nonneg hn (add_nonneg hs.le (mul_nonneg hp.1 hd.1)))
    hp.2).trans (mul_le_mul_of_nonneg_left (by rw [mul_div_assoc]; linarith only [hp',hh,hs']) hn)

theorem Plan.total_bound (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) {p : ℝ}
    (ht : a.Tangency i p) (hw : width m r ≤ (a.state i).width) :
    avg (a.live i) p (total (a.live i) (flag a i)) ≤
      M m r * (N (freeBits m r):ℝ) * (2*Signed.slope (a.logOdds i p)/width m r) := by
  have hp := Set.Ioo_subset_Icc_self ht.interior
  have hs := Signed.slope_pos (a.logOdds i p)
  have h₁ : width m r ≤ 1 :=
    (ht.tangent.le.trans (mul_le_of_le_one_left hs.le hp.2)).trans (by linarith only [ht.half])
  have hn : ((a.live i).card:ℝ) ≤ M m r * (N (freeBits m r):ℝ) := by
    rw [a.card_live i hi,a.count]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (N_pos_cast _).le
  rw [a.total_eq i hi,ht.derivative]
  exact (total_aux (Nat.cast_nonneg _) hp hs (width_pos m r) hw h₁ ht.curvature).trans
    (mul_le_mul_of_nonneg_right hn (div_nonneg (by positivity) (width_pos m r).le))

private theorem scale_aux {a B w M f s τ : ℝ} (ha : 0 < a) (hb : 0 < B) (hw : 0 < w)
    (hf : 0 < f) (hs : 0 < s) (h : 16*M ≤ a*B*w*τ) :
    4/(a/2*B) * (M*f*(2*s/w)) ≤ f*(s*τ) := by
  field_simp
  linarith only [h]

theorem Plan.coupled_rank (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r)
    {p : ℝ} (ht : a.Tangency i p) (hw : width m r ≤ (a.state i).width)
    (hp : balance m r / 2 ≤ p) (hp' : balance m r / 2 ≤ 1-p)
    {H : Finset (Point m) → ℝ}
    (hH : Test (a.fiber i) (1/(N (cellBits m r):ℝ)) H)
    (hL : ∀ O, H (O ∩ a.fiber i) ≤ a.fiberRank i O) :
    avg (a.fiber i) (p*a.column i p) H ≤
      (N (freeBits m r):ℝ) * (a.localRank i p + Signed.slope (a.logOdds i p)*τ m r i) := by
  have ha : 0 < balance m r := (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le hb
  have hp0 := Set.Ioo_subset_Icc_self ht.interior
  have he (j : Point m) (hj : j ∈ a.fiber i) :
      avg (a.live i) p (flag a i j) = p * a.column i p := by
    have h : label r j = label r (a.target i) :=
      (mem_filter.mp hj).2.trans (a.canonical i hi).symm
    rw [equal_means a i p h,Dependency.target a i hi]
  have hc : p*a.column i p ∈ Set.Icc (0:ℝ) 1 := by
    rw [← Dependency.target a i hi p]
    constructor
    · rw [← Mask.total (a.live i) p 0]
      apply avg_mono _ hp0.1 hp0.2
      intro O
      unfold flag
      split <;> norm_num
    · conv_rhs => rw [← Mask.total (a.live i) p 1]
      apply avg_mono _ hp0.1 hp0.2
      intro O
      unfold flag
      split <;> norm_num
  have hh := hH.comparison (filter_subset _ _) (a.flags i) hc he (by positivity) hp hp'
    (root_pos m r) (by positivity) (root_eq m r)
  apply le_trans hh
  rw [mul_add]
  apply add_le_add
  · have hid : (N (freeBits m r):ℝ) * a.localRank i p =
        avg (a.live i) p (fun O => (a.fiberRank i (a.dependencies i O):ℝ)) := by
      unfold Plan.localRank
      rw [mul_div_cancel₀ _ (N_pos_cast _).ne',← Mask.expect_map]
    rw [hid]
    apply avg_mono _ hp0.1 hp0.2
    intro O
    have heq : selected (a.fiber i) (flag a i) O = a.dependencies i O ∩ a.fiber i := by
      ext x
      by_cases hx : x ∈ a.dependencies i O <;> simp [selected,flag,hx]
    rw [heq]
    exact hL _
  · have hb' := root_pos m r
    exact (mul_le_mul_of_nonneg_left (a.total_bound i hi.le ht hw) (by positivity)).trans
      (scale_aux ha hb' (width_pos m r) (N_pos_cast _) (Signed.slope_pos _) (error_budget hm hb i))

/-- Rank coupling on the physical fiber. Both sides use exactly the
same marginal observation probability for the dependency indicator. -/
theorem Plan.coupling (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (hm : 10^24 ≤ m) (hr : r < m) (hb : scale m ≤ balance m r)
    {t : ℕ} (ht : a.firstOrder i t) {p : ℝ} (hx : a.Tangency i p)
    (hw : width m r ≤ (a.state i).width)
    (hp : balance m r / 2 ≤ p) (hp' : balance m r / 2 ≤ 1-p) :
    Overlap.avg (1/2) (cellBits m r)
      (fun k => cellRank (freeBits m r - cellBits m r) (a.order i t - k) (p*a.column i p))
    ≤ a.localRank i p + Signed.slope (a.logOdds i p) * τ m r i := by
  obtain ⟨H,hL,hE,h₁,h₂⟩ :=
    a.shear_certificate i hi hr ht (frame_sizes hm hb).2 (p*a.column i p)
  apply le_of_mul_le_mul_left _ (N_pos_cast (freeBits m r))
  rw [← hE]
  exact a.coupled_rank i hi hm hb hx hw hp hp' ⟨h₁,h₂⟩ hL

theorem Plan.localData (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (hm : 10^24 ≤ m) (hr : r < m) (hb : scale m ≤ balance m r)
    (hw : width m r ≤ (a.state i).width)
    (hw' : width m r ≤ (a.state (i+1)).width)
    {p : ℝ} (ht : a.Tangency i p)
    (he : a.column i p ≤ (1+τ m r i)*Signed.slope (a.logOdds i p))
    (h : Overlap.Margins (a.startRate i) p (τ m r i) (1/100000) (balance m r) (a.loss i)
      ((a.loss i) ^ (Overlap.rho (freeBits m r) (cellBits m r)))) :
    ∃ t, LocalData a i p t (1/100000) := by
  obtain ⟨t,hu⟩ := a.firstOrder_exists i hi
  refine ⟨t,hu,a.supported i hi hr hu,h,(width_pos _ _).trans_le hw,hw',ht.contact,he,
    fun k _ => a.independent i t hm hb h k,a.coupling i hi hm hr hb hu ht hw ?_ ?_⟩
  · linarith only [h.positive,h.low,(abs_le.mp h.near).1]
  · linarith only [h.positive,h.high,(abs_le.mp h.near).2]

end
end RM.History
