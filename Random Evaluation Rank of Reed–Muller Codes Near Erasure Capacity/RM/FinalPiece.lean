import RM.MarginBridge
import RM.MinorMixture
import RM.MinorDiscard
import RM.WindowSchedule

namespace RM.History
open Finset Coarse Contact
noncomputable section
variable {m r : ℕ}

private theorem label_eq {x y : Point m}
    (h : ∀ j : Fin m, j.val < labelBits m r → (j ∈ x ↔ j ∈ y)) : label r x = label r y := by
  ext j
  by_cases hj : j.val < labelBits m r
  · simp [label,hj,h j hj]
  · simp [label,hj]

namespace Plan

def last (a : Plan m r) (hr : r < m) : Piece m (labelBits m r) where
  r := r
  hr := hr
  Z := a.zeros a.h
  U := a.live a.h
  dis := disjoint_left.mpr fun _ => a.zeros_exclusive _
  zero := by
    intro x y he hx
    simpa only [Plan.zeros,mem_filter,mem_univ,← label_eq he] using hx
  free := fun x y he hx => a.saturated_live a.h x hx y (label_eq he)

variable (a : Plan m r)

theorem last_rate (hr : r < m) :
    (a.last hr).rank (a.last hr).U = (a.last hr).n * (a.state a.h).rate :=
  (a.dimension a.h le_rfl).symm

theorem last_n (hr : r < m) : 0 < (a.last hr).n := a.live_pos _ le_rfl

theorem last_identity (hr : r < m) (q : ℝ) :
    (a.last hr).J q =
      (a.last hr).n * ((a.state a.h).red q + (a.state a.h).rate - q) := by
  let B := a.last hr
  have he : B.n * (a.state a.h).red q =
      Support.avg B.U q (fun O => (O.card:ℝ) - B.rank O) :=
    red_card a _ (a.live_card_pos _ le_rfl) q
  have hd (x y : Finset (Point m) → ℝ) :
      Support.avg B.U q (fun O => x O-y O) = Support.avg B.U q x - Support.avg B.U q y := by
    simp only [Support.avg,mul_sub,sum_sub_distrib]
  rw [hd,Mask.card] at he
  change B.J q = B.n * _
  have hr' : B.rank B.U = B.n * (a.state a.h).rate := a.last_rate hr
  unfold Piece.J Piece.residualDim
  rw [hd,Mask.total,hr']
  unfold Piece.n at he ⊢
  linarith only [he]

theorem last_dual (hr : r < m) (q : ℝ) :
    (a.last hr).dual.J (1-q) = (a.last hr).n * (a.state a.h).red q := by
  rw [Piece.J_dual,a.last_identity,a.last_rate]
  ring

theorem last_cuts (hr : r < m) (h : ∀ T ⊆ a.live a.h,
    (a.state a.h).rate * T.card ≤ (minorRank r (a.zeros a.h) T:ℝ)) :
    (a.last hr).CutFree (a.state a.h).rate ∧
      (a.last hr).dual.CutFree (1-(a.state a.h).rate) := by
  let B := a.last hr
  have hx (T : Finset (Point m)) (hT : T ⊆ B.U) :
      (a.state a.h).rate * T.card ≤ B.rank T := h T hT
  constructor
  · intro T ht
    have hh := hx (B.U \ T) sdiff_subset
    rw [card_sdiff_of_subset ht,Nat.cast_sub (card_le_card ht)] at hh
    change B.rank B.U - B.rank (B.U \ T) ≤ _
    have hr' : B.rank B.U = B.U.card * (a.state a.h).rate := a.last_rate hr
    linarith only [hh,hr']
  · intro T ht
    have ht' : T ⊆ B.U := ht
    change B.dual.k T ≤ _
    rw [Piece.k,Piece.residualDim,B.dual_U,B.dual_rank (Subset.refl _),B.dual_rank sdiff_subset,
        Finset.sdiff_sdiff_eq_self ht',card_sdiff_of_subset ht',Nat.cast_sub (card_le_card ht'),
        show B.U \ B.U = ∅ from Finset.sdiff_self _,show B.rank ∅ = 0 by simp [Piece.rank_diff]]
    linarith only [hx T ht']

theorem last_proximity (hm : 10^24 ≤ m) (hr : r < m) (hb : scale m ≤ balance m r) :
    let p := (a.state a.h).rate
    999999/1000000 * balance m r ≤ min p (1-p) ∧
      min p (1-p) ≤ 1000001/1000000 * balance m r := by
  have hd := a.drift a.h le_rfl hr
  have hh : |(a.now a.h).rate - a.startRate a.h| =
      |(a.state a.h).rate - rate m r| := by
    unfold Plan.now Plan.startRate
    cases a.rev a.h
    · rfl
    · change |1-(a.state a.h).rate - (1-rate m r)| = _
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
  rw [hh,abs_le] at hd
  have hs := small_power hm hb (A_slack hm hb)
  have he : (2:ℝ)^(-A m r) ≤ balance m r / 100000000 :=
    (le_mul_of_one_le_left (by positivity)
      (show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega))).trans hs
  have ha := (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le hb
  have hl : balance m r ≤ rate m r := min_le_left _ _
  have hu : balance m r ≤ 1-rate m r := min_le_right _ _
  dsimp only
  constructor
  · apply le_min <;> linarith only [hd.1,hd.2,he,ha,hl,hu]
  · rcases min_choice (rate m r) (1-rate m r) with h|h
    · apply (min_le_left _ _).trans
      change balance m r = _ at h
      linarith only [h,hd.2,he,ha]
    · apply (min_le_right _ _).trans
      change balance m r = _ at h
      linarith only [h,hd.1,he,ha]

theorem last_control {p β : ℝ} (hm : 10^24 ≤ m) (hc : centralCut m ≤ balance m r)
    (ha : 999999/1000000 * balance m r ≤ min p (1-p))
    (ha' : min p (1-p) ≤ 1000001/1000000 * balance m r)
    (hβ : 2*β ≤ (min p (1-p))^2/100) :
    Control m (labelBits m r) (terminalShift m r) p β := by
  have hb := scale_of_central hc
  have hu := (label_bounds (by omega) hb).2
  have hd : labelBits m r ≤ m := by
    exact_mod_cast (show (labelBits m r:ℝ) ≤ m by
      linarith only [hu,Nat.cast_nonneg (α:=ℝ) m])
  have hd' : (999/1000:ℝ)*m ≤ m-labelBits m r := by
    linarith only [hu,Nat.cast_nonneg (α:=ℝ) m]
  have hl : (999/1000:ℝ)*m ≤ ((m-labelBits m r:ℕ):ℝ) := by
    rw [Nat.cast_sub hd]; exact hd'
  exact Piece.control hd rfl (by have := (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le hb
                                 linarith only [this,ha]) hβ
    (window_pair hm hl (Nat.sub_le _ _) hc ha ha')
    (window_raise hm hl (Nat.sub_le _ _) hc ha ha')

theorem last_three (hm : 10^24 ≤ m) (hr : r < m) (hc : centralCut m ≤ balance m r)
    (h : ∀ T ⊆ a.live a.h,
      (a.state a.h).rate * T.card ≤ (minorRank r (a.zeros a.h) T:ℝ)) :
    Signed.ThreePoints (a.state a.h) (width m r) := by
  let B := a.last hr
  let p := (a.state a.h).rate
  let v := (a.state a.h).width
  have hb := scale_of_central hc
  have hn : 0 < B.n := a.last_n hr
  have ht : B.Room (terminalShift m r) := by
    obtain ⟨hl,hu⟩ := window_room hm hc hr
    exact ⟨hu,show m-1-r+terminalShift m r < m by omega⟩
  obtain ⟨ha,ha'⟩ := a.last_proximity hm hr hb
  obtain ⟨β,w,e,hs,hw,he,hβ⟩ := window_schedule hm hc ha ha'
  have hv : w ≤ v := hw.le.trans (a.width_terminal hm hr hb)
  have hc₁ := last_control hm hc ha ha' hβ
  have hc₂ : Control m (labelBits m r) (terminalShift m r) (1-p) β := by
    apply last_control hm hc <;> rw [sub_sub_cancel,min_comm]
    · exact ha
    · exact ha'
    · exact hβ
  obtain ⟨hf,hf'⟩ := a.last_cuts hr h
  have hpos : 0 < v := hs.width.trans_le hv
  refine ⟨hpos,?_,?_,?_⟩
  · have hh := (B.center_bound hs hc₁ ht).le hf
    have hc' : 0 ≤ Signed.soft (-1) := Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)
    have h₁ : B.J p = B.n * (a.state a.h).red p := by
      unfold B p
      rw [a.last_identity,add_sub_cancel_right]
    change (a.state a.h).red p ≤ v * _
    apply le_of_mul_le_mul_left _ hn
    rw [← h₁,mul_comm B.n]
    exact hh.trans (mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_right hv hc')) hn.le)
  · intro hl
    have hh := B.dual.shifted hs.reverse hc₂ ht.dual hf'
    have h₀ : 0 ≤ 1-p+w := add_nonneg hs.reverse.pos.le hs.width.le
    have h₁ := B.dual.decreases h₀ (show 1-p+w ≤ 1-(p-v) by linarith only [hv])
      (sub_le_self 1 hl)
    have h₂ : B.dual.J (1-(p-v)) = B.n * (a.state a.h).red (p-v) :=
      a.last_dual hr _
    change (a.state a.h).red (p-v) ≤ _
    apply le_of_mul_le_mul_left _ hn
    rw [← h₂,mul_comm B.n]
    exact h₁.trans hh
  · intro hu
    have hh := B.shifted hs hc₁ ht hf
    have h₀ : 0 ≤ p+w := add_nonneg hs.pos.le hs.width.le
    have h₁ := B.decreases h₀ (show p+w ≤ p+v by linarith only [hv]) hu
    have h₂ : B.J (p+v) = B.n * ((a.state a.h).red (p+v) - v) := by
      unfold B p
      rw [a.last_identity]
      ring
    change (a.state a.h).red (p+v)-v ≤ _
    apply le_of_mul_le_mul_left _ hn
    rw [← h₂,mul_comm B.n]
    exact h₁.trans hh

end Plan
end
end RM.History
