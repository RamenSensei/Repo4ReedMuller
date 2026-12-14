import RM.Margin

/-! Both margins and the tolerance tests on the actual plan. -/
namespace RM.History.Plan
open Real
noncomputable section

variable {m r i t : ℕ} {a : Plan m r} {p η : ℝ}

theorem start_rate_eq (a : Plan m r) (i : ℕ) (hr : r < m) :
    a.startRate i = RM.rate m (a.baseOrder i) := by
  unfold Plan.startRate Plan.baseOrder
  cases a.rev i
  · rfl
  · exact (dual_rate hr).symm

theorem start_rate_bounds (a : Plan m r) (i : ℕ) :
    balance m r ≤ a.startRate i ∧ a.startRate i ≤ 1 - balance m r := by
  have h₀ : balance m r ≤ RM.rate m r := min_le_left _ _
  have h₁ : balance m r ≤ 1-RM.rate m r := min_le_right _ _
  unfold Plan.startRate
  split <;> constructor <;> linarith only [h₀,h₁]

theorem Tangency.margins (h : a.Tangency i p)
    (hi : i < a.h) (hm : 10^24 ≤ m) (hr : r < m)
    (hc : centralCut m ≤ balance m r) (hb : scale m ≤ balance m r)
    (ht : a.firstOrder i t) (hcut : Guard.level m r < t)
    (hη : 0 ≤ η) (hη' : η ≤ 1/100000) :
    Overlap.Margins (a.startRate i) p (τ m r i) η (balance m r) (a.loss i)
      ((a.loss i) ^ (Overlap.rho (freeBits m r) (cellBits m r))) := by
  have h₀ : a.baseOrder i = r ∨ a.baseOrder i = m-1-r := by
    unfold Plan.baseOrder
    split <;> simp
  have hh := Margin.binomial hm hc hb h₀ hr hcut
  have ha := a.start_rate_bounds i
  refine ⟨(Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le hb,ha.1,ha.2,
    a.loss_nonneg i hi,by unfold τ; positivity,a.tau_le_one i hi hb,
    Contact.tau_sq (hi.trans_eq a.h_eq) hm hb,hη,hη',h.near hi.le hm hr hb,?_,?_⟩
  · rw [a.supported i hi hr ht,a.order_eq i t hr,a.start_rate_eq i hr]
    exact hh.1
  · rw [a.supported i hi hr ht,a.order_eq i t hr,a.start_rate_eq i hr]
    exact hh.2

theorem Secure.margins (hs : a.Secure i) (h : a.Tangency i p)
    (hi : i < a.h) (hm : 10^24 ≤ m) (hr : r < m)
    (hc : centralCut m ≤ balance m r) (hb : scale m ≤ balance m r)
    (ht : a.firstOrder i t) (hη : 0 ≤ η) (hη' : η ≤ 1/100000) :
    Overlap.Margins (a.startRate i) p (τ m r i) η (balance m r) (a.loss i)
      ((a.loss i) ^ (Overlap.rho (freeBits m r) (cellBits m r))) :=
  h.margins hi hm hr hc hb ht (hs.order_bound hm hb ht) hη hη'

end
end RM.History.Plan
