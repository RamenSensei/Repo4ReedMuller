import RM.MarginPlan
import RM.Coupling
import RM.Cut

/-! No numerical, derivative, eligibility or coupling hypothesis remains
for a chosen action at a secure prefix. -/
namespace RM.History.Plan
noncomputable section

variable {m r i : ℕ} {a : Plan m r}

theorem Secure.fiberContact (hs : a.Secure i) (hi : i < a.h)
    (hm : 10^24 ≤ m) (hr : r < m)
    (hc : centralCut m ≤ balance m r) (hb : scale m ≤ balance m r)
    {p : ℝ} (hp : a.Candidate i p) : a.fiberContact i := by
  apply hp.fiberContact
  intro _ hx he
  obtain ⟨t,ht⟩ := a.firstOrder_exists i hi
  have hh := hs.margins hx hi hm hr hc hb ht (η:=1/100000) (by norm_num) le_rfl
  obtain ⟨u,hu⟩ := a.localData i hi hm hr hb (a.width_floor i hi.le hm hr hb)
    (a.width_floor (i+1) hi hm hr hb) hx he hh
  exact ⟨u,1/100000,hu⟩

theorem secure_contacts (hm : 10^24 ≤ m) (hr : r < m)
    (hc : centralCut m ≤ balance m r) (hb : scale m ≤ balance m r)
    (hs : Guard.Sparse (labelBits m r) (Guard.level m r)
      (balance m r / 5000) (Guard.cutoffSize m r)) :
    ∃ b : Plan m r, b.Secure b.h ∧ ∀ j < b.h, b.fiberContact j := by
  obtain ⟨b,hsb,hb'⟩ := secure_sequence hm hr hb hs
  refine ⟨b,hsb,fun j hj => ?_⟩
  obtain ⟨p,hp⟩ := hb' j hj
  exact (hsb.prev hj.le).fiberContact hj hm hr hc hb hp

/-- A single genuine plan with the contact and rank conclusions at every step. -/
theorem central_contacts (hm : 10^24 ≤ m) (hr : r < m)
    (hc : centralCut m ≤ balance m r) :
    ∃ b : Plan m r, b.Secure b.h ∧ (∀ j < b.h, b.fiberContact j) ∧
      ∀ i ≤ b.h, ∀ T ⊆ b.live i,
        (b.state i).rate * T.card ≤ (minorRank r (b.zeros i) T : ℝ) := by
  obtain ⟨b,hs,hb⟩ := secure_contacts hm hr hc (Contact.scale_of_central hc)
    (central_guard hm hc)
  exact ⟨b,hs,hb,fun i hi T ht => (hs.prev hi).rank hi hm hr hc T ht⟩

end
end RM.History.Plan
