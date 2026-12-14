import RM.MinorShort

namespace RM.Coarse
open Finset History Support Pivotal Iso Real
noncomputable section

def tail (m : ℕ) := exp (-4 * (m:ℝ)^2)

structure Schedule (m t : ℕ) (p β w e y : ℝ) : Prop where
  pos : 0 < p
  lt : p < 1
  beta : 0 < β
  width : 0 < w
  center : 0 < e
  out : 0 < y
  log : Real.log (1/β) ≤ m
  fit : p+w ≤ 1
  rev : 1-p+w ≤ 1
  step : discardShift m t ≤ w/2
  pay : discardShift m t + tail m ≤ β*e
  outer : tail m ≤ β*y
  slope : 2*e ≤ β*w

variable {m b t : ℕ} {p β w e y : ℝ}

theorem Schedule.reverse (h : Schedule m t p β w e y) : Schedule m t (1-p) β w e y :=
  ⟨sub_pos.mpr h.lt,sub_lt_self _ h.pos,h.beta,h.width,h.center,h.out,h.log,h.rev,
   by rw [sub_sub_cancel]; exact h.fit,h.step,h.pay,h.outer,h.slope⟩

namespace Piece
variable (A : Piece m b)

def Room (t : ℕ) := A.r+t < m ∧ A.dual.r+t < m

theorem Room.dual {A : Piece m b} (h : A.Room t) : A.dual.Room t :=
  ⟨h.2,by rw [dual_dual]; exact h.1⟩

theorem Room.short {A : Piece m b} (h : A.Room t)
    {T : Finset (Point m)} (ht : T ⊆ A.U) (hs : Stable b T) :
    (A.shorten T ht hs).Room t := h

end Piece

structure Control (m b t : ℕ) (p β : ℝ) : Prop where
  pair : ∀ A : Piece m b, A.Room t →
    p*A.checks t + (1-p)*A.dual.checks t ≥ (p*(1-p)+2*β)*A.n
  upward : ∀ A : Piece m b, A.Room t → A.CutFree p → 3*β*A.n ≤ A.checks t

end
end RM.Coarse
