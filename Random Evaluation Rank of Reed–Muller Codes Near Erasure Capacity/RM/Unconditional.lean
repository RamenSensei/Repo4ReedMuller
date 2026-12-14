import RM.FinalPiece
import RM.Contract
import RM.Consequences

/-! The estimates below have no geometric or probabilistic inputs. -/
namespace RM

theorem central_fibers {m r : ℕ} (hm : 10^24 ≤ m) (hr : r < m)
    (hc : centralCut m ≤ balance m r) : FiberInput m r := by
  obtain ⟨a,_,hc',h⟩ := History.Plan.central_contacts hm hr hc
  exact ⟨a,hc',a.last_three hm hr hc (h a.h le_rfl)⟩

theorem square_all {m : ℕ} (hm : 10^24 ≤ m) (r : ℕ) : Square m r := by
  rcases le_total (balance m r) (centralCut m) with h | h
  · exact square_exterior (by omega) h
  have hb := History.Contact.scale_of_central h
  have ha := (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le hb
  have hr := Transitive.order_lt (show rate m r < 1 by
    have hh : balance m r ≤ 1-rate m r := min_le_right _ _
    linarith only [ha,hh])
  exact critical_iid m r (fun _ => (central_fibers hm hr h).toComparison hm hb)

theorem lower_mean : LowerMean := ⟨10^24,fun _ hm r _ _ _ => square_all hm r⟩

theorem uniform_scaling : UniformScaling := scaling_of_lower lower_mean

theorem main_theorem : ∀ c : ℝ, 0 < c → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ r ≤ m, paper m r c := uniform_iff.mp uniform_scaling

theorem conjecture14_proved :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, ∀ e η : ℝ,
      rate m r ≤ 1 - e → 0 ≤ η → η < e - (N m:ℝ)^(-(1/50000:ℝ)) →
      bec m r η ≤ errorBound m := conjecture14 uniform_scaling

theorem conjecture16_proved :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, ∀ e η : ℝ,
      rate m r ≤ 1 - e → (N m:ℝ)^(-(1/50000:ℝ)) < e → e < 1/2 →
      0 ≤ η → η < e^2 → bec m r η ≤ errorBound m := conjecture16 uniform_scaling

theorem remark15_proved :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m,
      let k := K m r + ⌈(N m:ℝ)^(1 - 1/50000:ℝ)⌉₊
      k ≤ N m →
      fixed k (indicatorOf (fun O : Finset (Point m) =>
        ∃ a : Message m r, a ≠ 0 ∧ ∀ x ∈ O, eval a x = 0)) ≤ errorBound m := remark15 uniform_scaling

end RM
