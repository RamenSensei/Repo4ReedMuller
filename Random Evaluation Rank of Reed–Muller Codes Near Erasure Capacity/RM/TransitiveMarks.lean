import RM.DualMean
import RM.Discard
import RM.CellRank

/-!
Independent masks on a full cube. Differentiating the exact identity
between the two mean defects bounds a weighted sum of mark probabilities.
The only orientation change here is ordinary Reed--Muller duality.
-/
namespace RM.Transitive
open Pivotal Iso Finset Real
noncomputable section

variable {m r t : ℕ} {p q : ℝ}

def losses (m r : ℕ) (p : ℝ) :=
  iid p (fun O => ∑ i, diff (mean m r) O i)

theorem loss_sum (hr : r < m) (hp : 0 < p) (hp' : p < 1) :
    p * losses m r p + (1-p) * losses m (m-1-r) (1-p) =
      (N m:ℝ) * (p*(1-p)) := by
  have ha := iid_derivative p hp' (mean m r)
  have hb := iid_derivative (1-p) (by linarith only [hp]) (mean m (m-1-r))
  have hd := ha.sub (hb.comp p ((hasDerivAt_id p).const_sub 1))
  have he : (fun x => iid x (mean m r)) -
      (fun x => iid x (mean m (m-1-r))) ∘ (fun x : ℝ => 1 - x) =
      (fun x => (K m r:ℝ) - (N m:ℝ) * id x) := by
    funext x
    simp only [Pi.sub_apply, Function.comp_apply, id_eq, ← dual_redundancy hr,
      mean_redundancy]
  rw [he] at hd
  have hh := hd.unique (((hasDerivAt_id p).const_mul (N m:ℝ)).const_sub (K m r:ℝ))
  rw [sub_sub_cancel] at hh
  have h0 := sub_pos.mpr hp'
  field_simp at hh
  unfold losses
  linarith only [hh]

theorem mark_le_loss (h : r+t < m) (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Point m) :
    ((N m:ℝ) * (1 - rate m (r+t))) * iid p (marked m r t i) ≤ losses m r p := by
  rw [← dual_rate h, N_mul_rate]
  apply (mark_vs_active h hp hp' i).trans
  unfold losses iid
  rw [sum_comm]
  refine sum_le_sum fun O _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => active_defect_drop j O)
    (mass_nonneg hp hp' O)

theorem mark_pair (hr : r+t < m) (hs : m-1-r+t < m) (hp : 0 < p) (hp' : p < 1)
    (i j : Point m) :
    p * (1 - rate m (r+t)) * iid p (marked m r t i) +
      (1-p) * (1 - rate m (m-1-r+t)) * iid (1-p) (marked m (m-1-r) t j)
      ≤ p * (1-p) := by
  apply le_of_mul_le_mul_left _ (N_pos_cast m)
  have h₁ := mul_le_mul_of_nonneg_left (mark_le_loss hr hp.le hp'.le i) hp.le
  have h₂ := mul_le_mul_of_nonneg_left
    (mark_le_loss (r:=m-1-r) (t:=t) hs (sub_nonneg.mpr hp'.le) (sub_le_self 1 hp.le) j)
    (sub_nonneg.mpr hp'.le)
  linarith only [h₁, h₂, loss_sum (show r < m by omega) hp hp']

theorem mark_either (hr : r+t < m) (hs : m-1-r+t < m) (hp : 0 < p) (hp' : p < 1)
    {b : ℝ} (h :
      p * (1-p) < (1-b) * (p * (1 - rate m (r+t)) +
        (1-p) * (1 - rate m (m-1-r+t)))) :
    (∀ i, iid p (marked m r t i) ≤ 1-b) ∨
    (∀ i, iid (1-p) (marked m (m-1-r) t i) ≤ 1-b) := by
  by_contra! hno
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hno
  have h₁ := mul_le_mul_of_nonneg_left hi.le
    (mul_nonneg hp.le (sub_nonneg.mpr (rate_mem m (r+t)).2))
  have h₂ := mul_le_mul_of_nonneg_left hj.le
    (mul_nonneg (sub_nonneg.mpr hp'.le) (sub_nonneg.mpr (rate_mem m (m-1-r+t)).2))
  linarith only [h₁,h₂,h,mark_pair hr hs hp hp' i j]

theorem mean_nonneg (m r : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ iid p (mean m r) :=
  sum_nonneg fun O _ => mul_nonneg (mass_nonneg hp hp' O) (Nat.cast_nonneg _)

theorem mean_decreases (m r : ℕ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    iid q (mean m r) ≤ iid p (mean m r) := by
  have ha : Antitone (mean m r) := fun _ _ h => Nat.cast_le.mpr (defect_anti r h)
  simpa only [Support.avg, powerset_univ, card_univ, iid, mass] using
    Support.avg_anti univ hp hpq hq ha

theorem red_increases (hr : r < m) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    iid p (redundancy m r) ≤ iid q (redundancy m r) := by
  rw [dual_redundancy hr, dual_redundancy hr]
  exact mean_decreases _ _ (sub_nonneg.mpr hq) (sub_le_sub_left hpq _) (sub_le_self _ hp)

theorem mean_lipschitz (hr : r < m) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    iid p (mean m r) ≤ iid q (mean m r) + (N m:ℝ) * (q-p) := by
  linarith only [mean_redundancy m r p, mean_redundancy m r q,red_increases hr hp hpq hq]

theorem mean_of_mark (hp : 0 ≤ p) (hq : p + discardShift m t ≤ 1)
    {b : ℝ} (hb : 0 < b) (hlog : log (1/b) ≤ m)
    (h : ∀ i, iid p (marked m r t i) ≤ 1-b) :
    iid (p + discardShift m t) (mean m r) ≤ (N m:ℝ)^2 * exp (-4 * (m:ℝ)^2) := by
  have hs : 0 ≤ p + discardShift m t := by unfold discardShift; positivity
  have hh : iid (p + discardShift m t) (fail m r) ≤
      (N m:ℝ) * exp (-4 * (m:ℝ)^2) := by
    apply (iid_union (A:=bad m r) hs hq
      (mark (rm m r) (rm m (r+t))) (fun O => defect_mark r t O)).trans
    rw [← card_point, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i _ => ?_
    exact discard_mark id Function.injective_id m t (fun _ hw => rm_mul hw)
      i hp hq hb hlog (h i)
  rw [sq (N m:ℝ), mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (N_pos_cast _).le)
  unfold iid
  rw [mul_sum]
  refine sum_le_sum fun O _ => ?_
  rw [mul_left_comm (N m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hs hq O)
  unfold fail indicatorOf bad mean
  split
  · rw [mul_one]
    exact Nat.cast_le.mpr ((defect_bounds r O).1.trans (K_le_N m r))
  next h0 =>
    rw [show defect r O = 0 by omega, Nat.cast_zero, mul_zero]

end
end RM.Transitive
