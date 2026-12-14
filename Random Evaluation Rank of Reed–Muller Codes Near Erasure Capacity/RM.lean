import RM.ExternalAudit
import RM.Specification
import RM.DualMean
import RM.Posterior
import RM.Projection
import RM.Contract
import RM.Discard
import RM.LocalBridge
import RM.Unconditional
import RM.Explicit

namespace RM

/-- Sufficient local hypotheses on actual mixed minors. This alternative
uses the comparison on a wider band than required by square_all. -/
theorem scaling_of_fibers (h : FiberComparison) : UniformScaling :=
  conditional_scaling (comparison_of_fibers h)

/-- A sufficient geometric input restricted to the lower half of
the remaining band. The inner plans can still use both orientations. -/
def LowerFibers : Prop :=
  ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r < m, 8 * scale m < rate m r →
    rate m r ≤ 1/2 → FiberInput m r

theorem scaling_of_lower_fibers (h : LowerFibers) : UniformScaling := by
  obtain ⟨m₀,hm₀⟩ := h
  apply scaling_of_lower
  apply lower_of_comparisons
  refine ⟨max m₀ (10^24), fun m hm r hr hl hh => ?_⟩
  have hpos : 0 ≤ scale m := by unfold scale; positivity
  have hb : scale m ≤ balance m r := le_min (by linarith only [hl,hpos]) (by linarith only [hl,hh,hpos])
  exact (hm₀ m ((le_max_left _ _).trans hm) r hr hl hh).toComparison
    ((le_max_right _ _).trans hm) hb

end RM
