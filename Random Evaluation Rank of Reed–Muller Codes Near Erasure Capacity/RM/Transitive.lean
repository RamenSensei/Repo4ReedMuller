import RM.TransitiveMean
import RM.Frame

/-!
Independent rank on a full cube. The proof covers every integer degree.
The sampling density stays away from zero and one on the explicit scale
in the theorem. The degree and the code rate have no such restriction.
-/
namespace RM
open Finset Real
noncomputable section

namespace Transitive
variable {m r : ℕ} {c : ℝ}

private def error (m r : ℕ) :=
  (N m:ℝ) * (1/100000 * rate m r * (1 - rate m r))

private theorem error_lower (h : rate m r ≤ 1/2) :
    1/10000000 + (N m:ℝ) * (rate m r/10000000) ≤ error m r := by
  have hn := rate_lower m r
  have hu := mul_le_mul_of_nonneg_right h (show 0 ≤ (N m:ℝ) * rate m r by
    linarith only [hn])
  unfold error
  linarith only [hu,hn]

private theorem low_rate (hm : 5*10^23 ≤ m) (h : rate m r ≤ 1/2)
    (hc : 10*minTail m ≤ c) (hc' : c ≤ 1) :
    iid c (mean m r) ≤ error m r ∨ iid c (redundancy m r) ≤ error m r := by
  have hc0 : 0 ≤ c := le_trans (by unfold minTail; positivity) hc
  by_cases ht : rate m r ≤ minTail m
  · have hh := mul_nonneg (N_pos_cast m).le (rate_mem m r).1
    exact Or.inl ((tiny hm ht hc hc').trans
      ((le_add_of_nonneg_right (by linarith only [hh])).trans (error_lower h)))
  have hb := (critical hm (le_of_not_ge ht) h).trans (error_lower h)
  rcases le_total (rate m r) c with hl | hl
  · exact Or.inl ((mean_decreases m r (rate_mem m r).1 hl hc').trans hb)
  · rw [critical_identity] at hb
    exact Or.inr ((red_increases (order_lt (by linarith only [h])) hc0 hl
      (rate_mem m r).2).trans hb)

private theorem full_red (hr : m ≤ r) (c : ℝ) : iid c (redundancy m r) = 0 := by
  have hk : K m r = N m := by
    have hh := N_mul_rate m r
    rw [rate_one hr,mul_one] at hh
    exact_mod_cast hh.symm
  apply sum_eq_zero
  intro O _
  have hn := rank_nullity r O
  have hu := (defect_bounds r O).2
  have hl := rank_le_size r O
  have he : O.card ≤ N m := by rw [← card_point]; exact card_le_univ O
  rw [redundancy, show obsRank r O = O.card by omega, sub_self, mul_zero]

private theorem any_rate (hm : 5*10^23 ≤ m)
    (hc : 10*minTail m ≤ c) (hc' : 10*minTail m ≤ 1-c) (r : ℕ) :
    iid c (mean m r) ≤ error m r ∨ iid c (redundancy m r) ≤ error m r := by
  have hh : 0 ≤ 10*minTail m := by unfold minTail; positivity
  by_cases hr : r < m
  case neg =>
    right
    simp [full_red (le_of_not_gt hr),error,rate_one (le_of_not_gt hr)]
  rcases le_total (rate m r) (1/2) with h | h
  · exact low_rate hm h hc (by linarith only [hh,hc'])
  have ht := low_rate (r:=m-1-r) hm (by rw [dual_rate hr]; linarith only [h])
    hc' (by linarith only [hc,hh])
  have he : error m (m-1-r) = error m r := by
    rw [error,error,dual_rate hr]
    ring
  rw [he, ← dual_redundancy hr,dual_redundancy (show m-1-r < m by omega),
    sub_sub_cancel,show m-1-(m-1-r)=r by omega] at ht
  exact Or.symm ht

theorem floor_nat (hm : 5*10^23 ≤ m)
    (hc : 10*minTail m ≤ c) (hc' : 10*minTail m ≤ 1-c) (r : ℕ) :
    Overlap.rankFloor c (1/100000) (rate m r) ≤
      iid c (fun O : Finset (Point m) => (obsRank r O:ℝ)) / N m := by
  have hn := N_pos_cast m
  have he : iid c (redundancy m r) =
      (N m:ℝ) * c - iid c (fun O : Finset (Point m) => (obsRank r O:ℝ)) := by
    have hcard := iid_card (Point m) c
    rw [card_point] at hcard
    rw [← hcard]
    simp only [redundancy, iid, mul_sub, sum_sub_distrib]
  have hmean := mean_redundancy m r c
  rw [← N_mul_rate] at hmean
  rw [Overlap.rankFloor, le_div_iff₀ hn]
  rcases any_rate hm hc hc' r with h | h
  · unfold error at h
    linarith only [he,hmean,h,mul_le_mul_of_nonneg_left (min_le_left (rate m r) c) hn.le]
  · unfold error at h
    linarith only [he,h,mul_le_mul_of_nonneg_left (min_le_right (rate m r) c) hn.le]

theorem floor_int (hm : 5*10^23 ≤ m)
    (hc : 10*minTail m ≤ c) (hc' : 10*minTail m ≤ 1-c) (j : ℤ) :
    Overlap.rankFloor c (1/100000) (Overlap.rate m j) ≤ History.cellRank m j c := by
  by_cases hj : j < 0
  · have he : Overlap.rate m j = 0 := by
      have hh : Overlap.ball j = (fun _ => 0) := by
        funext i
        exact if_neg (by omega)
      rw [Overlap.rate,hh,Overlap.avg_const]
    have hc0 : 0 ≤ c := le_trans (by unfold minTail; positivity) hc
    simp [History.cellRank,hj,he,Overlap.rankFloor,min_eq_left hc0]
  · rw [History.cellRank,if_neg hj]
    have he : Overlap.rate m j = rate m j.toNat := by
      exact (congrArg (Overlap.rate m) (Int.toNat_of_nonneg (le_of_not_gt hj))).symm.trans
        (Overlap.code_rate _ _)
    rw [he]
    exact floor_nat hm hc hc' j.toNat

theorem tail_density (hm : 5*10^23 ≤ m) :
    10*minTail m ≤ (2:ℝ)^(-(22/1000000:ℝ)*m) := by
  have hm' : 5*(10:ℝ)^23 ≤ m := by exact_mod_cast hm
  rw [minTail,← exp_log (by norm_num : (0:ℝ)<10),← exp_add,
      Real.rpow_def_of_pos (by norm_num),exp_le_exp]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),hm',
    mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]

end Transitive

namespace History
open RM.Transitive

theorem transitive_rank : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ (j : ℤ) (c : ℝ),
    (2:ℝ)^(-(22/1000000:ℝ)*d) ≤ c → (2:ℝ)^(-(22/1000000:ℝ)*d) ≤ 1-c →
    Overlap.rankFloor c (1/100000) (Overlap.rate d j) ≤ cellRank d j c := by
  exact ⟨5*10^23,fun _ hd j _ hc hc' =>
    floor_int hd ((tail_density hd).trans hc) ((tail_density hd).trans hc') j⟩

private theorem cell_size {m r : ℕ} (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    5*10^23 ≤ freeBits m r - cellBits m r ∧
    10*minTail (freeBits m r - cellBits m r) ≤ balance m r / 4 := by
  let d := freeBits m r - cellBits m r
  have hd : (99/100:ℝ) * m ≤ d := by
    have hh := (label_bounds (by omega) hb).2
    have hu : 8 * labelBits m r ≤ m := by
      have hl : (8:ℝ) * labelBits m r ≤ m := by
        linarith only [hh,Nat.cast_nonneg (α:=ℝ) m]
      exact_mod_cast hl
    have hh₁ : labelBits m r ≤ m := by omega
    have hh₂ : cellBits m r ≤ freeBits m r := by unfold cellBits freeBits; omega
    unfold d
    rw [Nat.cast_sub hh₂,freeBits,cellBits,Nat.cast_sub hh₁,Nat.cast_mul]
    push_cast
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) m]
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  constructor
  · have hh : 5*(10:ℝ)^23 ≤ d := by linarith only [hd,hm']
    exact_mod_cast hh
  · apply le_trans _ (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 4))
    change 10*minTail d ≤ scale m / 4
    rw [le_div_iff₀ (by norm_num),mul_right_comm,
      show (10:ℝ)*4 = 40 by norm_num,minTail,← exp_log (by norm_num : (0:ℝ)<40),
      ← exp_add,scale,show (N m:ℝ) = (2:ℝ)^m by simp [N],
      Real.rpow_def_of_pos (by positivity),log_pow,exp_le_exp]
    linarith only [hd,hm', log_le_sub_one_of_pos (by norm_num : (0:ℝ)<40),
      mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]

/-- The independent cell estimate at the actual comparison density.
It uses only the margins and size assumptions. No additional rank input
or restriction on the cell weight is required. -/
theorem Plan.independent {m r : ℕ} (a : Plan m r) (i t : ℕ) {p ε : ℝ} (hm : 10^24 ≤ m)
    (hb : scale m ≤ balance m r)
    (h : Overlap.Margins (a.startRate i) p (τ m r i) ε (balance m r) (a.loss i)
      ((a.loss i) ^ (Overlap.rho (freeBits m r) (cellBits m r)))) (k : ℕ) :
    Overlap.rankFloor (p*y m r i) (1/100000)
      (Overlap.rate (freeBits m r - cellBits m r) (a.order i t - k)) ≤
    cellRank (freeBits m r - cellBits m r) (a.order i t - k) (p*y m r i) := by
  obtain ⟨hd,hc⟩ := cell_size hm hb
  have hy : 1/2 ≤ y m r i := by unfold y; linarith only [h.τmin]
  have hy' : y m r i ≤ 1 := by unfold y; linarith only [h.τmax]
  apply floor_int hd
  · linarith only [hc,(abs_le.mp h.near).1,h.low,h.positive,mul_le_mul_of_nonneg_left hy h.p_pos.le]
  · linarith only [hc,(abs_le.mp h.near).2,h.high,h.positive,
      mul_le_mul_of_nonneg_left hy' h.p_pos.le]

end History
end
end RM
