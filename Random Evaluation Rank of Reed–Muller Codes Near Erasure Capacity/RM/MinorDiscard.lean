import RM.MinorSchedule

/-! Discard the sites with low activation probability after the
specified probability shift. Only the retained set must be invariant. -/
namespace RM.Coarse
open Finset History Support Pivotal Iso Real
noncomputable section

namespace Piece
variable {m b t : ℕ} (A : Piece m b) {p q β w e y : ℝ}

theorem discard (ht : A.r+t < m) (hp : 0 ≤ p) (hq : q ≤ 1) (hd : p+discardShift m t ≤ q)
    (hb : 0 < β) (hl : log (1/β) ≤ m)
    (hc : A.support p + 2*β*A.n ≤ A.checks t) :
    ((A.kept q (tail m)).card:ℝ) + β*A.n ≤ A.n := by
  let T := A.kept q (tail m)
  have hu : T ⊆ A.U := filter_subset _ _
  have hΔ : 0 ≤ discardShift m t := by unfold discardShift; positivity
  have hpq := (le_add_of_nonneg_right hΔ).trans hd
  have hhigh (x : Point m) (hx : x ∈ T) : 1-β ≤ iid p (A.markF t x) := by
    by_contra! hlow
    have hh := discard_mark id Function.injective_id m t (A.product A.r t)
      x hp (hd.trans hq) hb hl hlow.le
    have hx' : tail m < iid q (A.hit x) := (mem_filter.mp hx).2
    apply (not_lt.mpr hh)
    refine hx'.trans_le ((show iid q (A.hit x) ≤ iid q (A.markF t x) from ?_).trans
      (iid_decreases (A:=mark (A.code A.r) (A.code (A.r+t)) x) (fun _ _ h => mark_anti _ _ _ h) (add_nonneg hp hΔ) hd hq))
    unfold iid
    apply sum_le_sum
    intro O _
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg (hp.trans hpq) hq O)
    unfold hit markF indicatorOf
    split
    next h => rw [if_pos (active_mark h)]
    next => split <;> norm_num
  have hh := sum_le_sum hhigh
  rw [sum_const,nsmul_eq_mul] at hh
  have hcard : (T.card:ℝ) ≤ A.n := Nat.cast_le.mpr (card_le_card hu)
  change (T.card:ℝ) + β*A.n ≤ A.n
  linarith only [A.expected_mark ht hu ⟨hp,hpq.trans hq⟩,hh,hc,
    mul_le_mul_of_nonneg_left hcard hb.le]

theorem either_way (h : Schedule m t p β w e y)
    (hc : Control m b t p β) (ht : A.Room t) :
    A.support p + 2*β*A.n ≤ A.checks t ∨
      A.dual.support (1-p) + 2*β*A.dual.n ≤ A.dual.checks t := by
  have hh := A.loss_sum h.pos h.lt
  have h₀ := A.support_le (p:=p) ⟨h.pos.le,h.lt.le⟩
  have h₁ := A.dual.support_le (p:=1-p) ⟨h.reverse.pos.le,h.reverse.lt.le⟩
  by_contra! hno
  have hp := mul_lt_mul_of_pos_left hno.1 h.pos
  have hq := mul_lt_mul_of_pos_left hno.2 h.reverse.pos
  change (1-p)*_ < (1-p)*(A.dual.support (1-p)+2*β*A.n) at hq
  linarith only [hp,hq,hh,hc.pair A ht,mul_le_mul_of_nonneg_left h₀ h.pos.le,
    mul_le_mul_of_nonneg_left h₁ h.reverse.pos.le]

theorem size_lt {T : Finset (Point m)} (hn : A.U.Nonempty) (hb : 0 < β)
    (ht : (T.card:ℝ) + β*A.n ≤ A.n) : T.card < A.U.card := by
  have hh : 0 < A.n := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hc : (T.card:ℝ) < A.n := by linarith only [ht,mul_pos hb hh]
  exact Nat.cast_lt.mp hc

theorem bound_step (h : Schedule m t p β w e y) (ht : A.Room t)
    (hn : A.U.Nonempty) (ha : A.support p + 2*β*A.n ≤ A.checks t)
    (ih : ∀ B : Piece m b, B.U.card < A.U.card → B.Room t → B.Bound p e) :
    A.Bound p e := by
  let q := p+discardShift m t
  have hpq : p ≤ q := le_add_of_nonneg_right (by unfold discardShift; positivity)
  have hq : q ≤ 1 := by unfold q; linarith only [h.step,h.width,h.fit]
  let T := A.kept q (tail m)
  have hT : T ⊆ A.U := filter_subset _ _
  let B := A.shorten T hT (A.kept_stable q (tail m))
  have hs : (T.card:ℝ)+β*A.n ≤ A.n := A.discard ht.1 h.pos.le hq le_rfl h.beta h.log ha
  have hsize := A.size_lt hn h.beta hs
  obtain ⟨W,hw,hh⟩ := ih B hsize (ht.short _ _)
  have he : B.k W = A.k W := A.short_k hT _ hw
  rw [he] at hh
  refine ⟨W,hw.trans hT,?_⟩
  have h₀ := A.lipschitz h.pos.le hpq hq
  have h₁ : A.J q ≤ B.J q + tail m*A.n :=
    A.short_mean ⟨h.pos.le.trans hpq,hq⟩ (exp_pos _).le
  have h₂ := B.decreases h.pos.le hpq hq
  have h₃ : B.n+β*A.n ≤ A.n := hs
  have h₄ := mul_le_mul_of_nonneg_right h.pay (show 0 ≤ A.n by unfold n; positivity)
  have heq : q-p = discardShift m t := add_sub_cancel_left _ _
  rw [heq] at h₀
  linarith only [hh,h₀,h₁,h₂,h₄,mul_le_mul_of_nonneg_left h₃ h.center.le]

/-- Comparison with deterministic shortening, by strong induction on
the actual number of surviving coordinates. -/
theorem center_bound (h : Schedule m t p β w e y) (hc : Control m b t p β)
    (ht : A.Room t) : A.Bound p e := by
  induction A using (measure fun B : Piece m b => B.U.card).wf.induction with
  | h A ih =>
    rcases A.U.eq_empty_or_nonempty with h₀|hn
    · refine ⟨∅,empty_subset _,?_⟩
      simp [A.empty h₀,k,residualDim,n,h₀]
    rcases A.either_way h hc ht with ha|ha
    · exact A.bound_step h ht hn ha (fun B hB hroom => ih B hB hroom)
    · apply Bound.dual
      apply A.dual.bound_step h.reverse ht.dual hn ha
      intro B hB hroom
      apply Bound.dual
      rw [sub_sub_cancel]
      exact ih B.dual hB hroom.dual

theorem halfway (h : Schedule m t p β w e y) (hc : Control m b t p β)
    (ht : A.Room t) (hf : A.CutFree p) :
    A.support (p+w/2) ≤ β*A.n := by
  let s := p+w/2
  have hp : p ≤ s := le_add_of_nonneg_right (half_pos h.width).le
  have hs : s ≤ 1 := by unfold s; linarith only [h.fit,h.width]
  have hh := A.support_diff h.pos.le hp hs
  have h₀ := A.nonneg (p:=s) ⟨h.pos.le.trans hp,hs⟩
  have h₁ := (A.center_bound h hc ht).le hf
  have h₂ : (1-s) * (A.J p - A.J s) ≤ A.J p :=
    (mul_le_of_le_one_left (sub_nonneg.mpr (A.decreases h.pos.le hp hs))
        (sub_le_self 1 (h.pos.le.trans hp))).trans (sub_le_self _ h₀)
  have he : s-p = w/2 := add_sub_cancel_left _ _
  rw [he] at hh
  apply le_of_mul_le_mul_left _ (half_pos h.width)
  change w/2 * A.support s ≤ _
  linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_right h.slope
    (show 0 ≤ A.n from Nat.cast_nonneg _)]

/-- The probability on both sides of each recursive comparison stays
fixed at p+w. Select sites by activity at p+w. The bound on their
number uses the support estimate at p+w/2. -/
theorem shifted (h : Schedule m t p β w e y) (hc : Control m b t p β)
    (ht : A.Room t) (hf : A.CutFree p) : A.J (p+w) ≤ y*A.n := by
  induction A using (measure fun B : Piece m b => B.U.card).wf.induction with
  | h A ih =>
    rcases A.U.eq_empty_or_nonempty with h₀|hn
    · simp [A.empty h₀,n,h₀]
    let T := A.kept (p+w) (tail m)
    have hT : T ⊆ A.U := filter_subset _ _
    let B := A.shorten T hT (A.kept_stable (p+w) (tail m))
    have hcut : A.support (p+w/2) + 2*β*A.n ≤ A.checks t := by
      linarith only [A.halfway h hc ht hf,hc.upward A ht hf]
    have hs : B.n+β*A.n ≤ A.n := A.discard ht.1
      (by linarith only [h.pos,h.width]) h.fit (by linarith only [h.step]) h.beta h.log hcut
    have hh := ih B (A.size_lt (T:=T) hn h.beta hs) (ht.short _ _) (hf.short _ _)
    have h₁ : A.J (p+w) ≤ B.J (p+w) + tail m*A.n :=
      A.short_mean ⟨add_nonneg h.pos.le h.width.le,h.fit⟩ (exp_pos _).le
    linarith only [hh,h₁,mul_le_mul_of_nonneg_left hs h.out.le,
      mul_le_mul_of_nonneg_right h.outer (show 0 ≤ A.n from Nat.cast_nonneg _)]

end Piece
end
end RM.Coarse
