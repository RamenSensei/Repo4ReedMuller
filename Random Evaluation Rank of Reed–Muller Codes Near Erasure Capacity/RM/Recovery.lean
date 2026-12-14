import RM.Pivotal
import RM.SignedBridge
import RM.Events
import RM.Transfer

namespace RM
open Finset Pivotal Real
noncomputable section

def bad (m r : ℕ) (O : Finset (Point m)) := 0 < defect r O
def fail (m r : ℕ) := indicatorOf (bad m r)

theorem bad_anti (m r : ℕ) : Antitone (bad m r) :=
  fun _ _ h hb => lt_of_lt_of_le hb (defect_anti r h)

theorem fail_anti (m r : ℕ) : Antitone (fail m r) :=
  ind_anti fun _ _ h hb => bad_anti m r h hb

theorem bad_iff_collision {m r : ℕ} (O : Finset (Point m)) :
    bad m r O ↔ ∃ a b : Message m r, a ≠ b ∧ test r O a = test r O b := by
  rw [bad, Nat.pos_iff_ne_zero, Ne, defect_zero_iff]
  unfold Function.Injective
  push Not
  exact ⟨fun ⟨a,b,h,e⟩ => ⟨a,b,e,h⟩,fun ⟨a,b,e,h⟩ => ⟨a,b,h,e⟩⟩

theorem critical_fixed (m r : ℕ) :
    fixed (K m r) (mean m r) ≤ iid (rate m r) (mean m r) + √(N m : ℝ) / 2 := by
  have ha : Antitone (mean m r) := by
    intro S T h
    exact Nat.cast_le.mpr (defect_anti r h)
  have hl : ∀ S T : Finset (Point m), S ⊆ T →
      mean m r S ≤ mean m r T + ((T.card:ℝ)-S.card) := by
    intro S T h
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (defect_loss r h)
    rw [Nat.cast_add, Nat.cast_sub (card_le_card h)] at hh
    exact hh
  have he := transfer_mean (k:=K m r) (by rw [card_point]; exact K_le_N m r)
    (rate_mem m r).1 (rate_mem m r).2 (by rw [card_point]; exact N_pos_cast m)
    (by rw [card_point]; exact N_mul_rate m r) ha hl
  rwa [card_point] at he

/-- Integrated threshold estimate used below. This is a proposition,
not a proof of the estimate. -/
def Threshold : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (A : Finset E → Prop), Antitone A →
    ∀ L : ℕ, 0 < L → (∀ O, (pivots A O).card = 0 ∨ L ≤ (pivots A O).card) →
      ∀ p v : ℝ, 0 ≤ p → 0 ≤ v → p + v ≤ 1 → iid p (indicatorOf A) ≤ 1/2 →
        iid (p+v) (indicatorOf A) ≤ exp (-(L:ℝ) * v^2 / 1600)

def marked (m r t : ℕ) (i : Point m) :=
  indicatorOf (mark (rm m r) (rm m (r+t)) i)

theorem mark_to_block (th : Threshold) {m r t : ℕ} {p v : ℝ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hpv : p+v ≤ 1)
    (hm : ∀ i, iid p (marked m r t i) ≤ 1/2) :
    iid (p+v) (fail m r) ≤ (N m:ℝ) * exp (-(2:ℝ)^(t+1) * v^2 / 1600) := by
  apply (iid_union (A:=bad m r) (add_nonneg hp hv) hpv
    (mark (rm m r) (rm m (r+t))) (fun O => defect_mark r t O)).trans
  rw [← card_point, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  have h := th (Point m) (mark (rm m r) (rm m (r+t)) i)
    (fun _ _ h => mark_anti _ _ i h) (2^(t+1)) (by positivity)
    (fun O => rm_mark_pivots r t O i) p v hp hv hpv (hm i)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem block_tail (th : Threshold) {m r : ℕ} {p v q : ℝ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hq : p+v ≤ q) (hq' : q ≤ 1)
    (h : iid p (fail m r) ≤ 1/2) :
    iid q (fail m r) ≤ exp (-(2:ℝ)^(m-r) * v^2 / 1600) := by
  have hv' : v ≤ q-p := by linarith
  have hb := th (Point m) (bad m r) (bad_anti m r) (2^(m-r)) (by positivity)
    (rm_block_pivots r) p (q-p) hp (hv.trans hv') (by linarith) h
  rw [add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat] at hb
  refine hb.trans (exp_le_exp.mpr ?_)
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hv' 2)
    (show (0:ℝ) ≤ 2^(m-r) by positivity)
  linarith only [ht]

end
end RM
