import RM.LossIdentity
import RM.Dependency
import RM.Frame

/-! Local rank gain on an actual mixed minor. The projection comparison
now follows from the actual deletion and translation symmetry. The
independent rank floor and the cell coupling remain hypotheses. -/
noncomputable section
namespace RM
namespace History
variable {m r : ℕ}

theorem Plan.projection (a : Plan m r) (i : ℕ) (hi : i < a.h)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    ((a.state (i+1)).fibers+1) * (a.now i).red p -
      (a.state (i+1)).fibers * (a.after i).red p ≤
      p * a.column i p - a.localRank i p :=
  a.projection_of_identities i hp (a.loss_identity i hi p) (a.dependency_identity i hi p)

theorem frame_sizes (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    0 < freeBits m r ∧ cellBits m r ≤ freeBits m r := by
  have hh := (label_bounds (by omega) hb).2
  have hl : 8 * labelBits m r ≤ m := by
    have hu : (8:ℝ) * labelBits m r ≤ m := by
      linarith only [hh,Nat.cast_nonneg (α:=ℝ) m]
    exact_mod_cast hu
  unfold freeBits cellBits
  omega

/-- Local estimates on a specific deletion. The degree t is constrained by
the actual punctures, and ε is the error coefficient for the cell rank.
All ranks in the two probabilistic inequalities are fixed by the plan. -/
structure LocalData (a : Plan m r) (i : ℕ) (p : ℝ) (t : ℕ) (ε : ℝ) : Prop where
  firstOrder : a.firstOrder i t
  supported : a.loss i = Overlap.rate (freeBits m r) (a.order i t)
  margins : Overlap.Margins (a.startRate i) p (τ m r i) ε (balance m r) (a.loss i)
    ((a.loss i) ^ (Overlap.rho (freeBits m r) (cellBits m r)))
  width_pos : 0 < (a.state i).width
  width_floor : width m r ≤ (a.state (i+1)).width
  contact : -(m:ℝ) ≤ a.logOdds i p ∧ a.logOdds i p ≤ 0
  eligible : a.column i p ≤ (1+τ m r i) * Signed.slope (a.logOdds i p)
  /-- The independent rank estimate for every possible cell weight. -/
  independent : ∀ k : ℕ, k ≤ cellBits m r →
    Overlap.rankFloor (p*y m r i) ε
      (Overlap.rate (freeBits m r - cellBits m r) (a.order i t - k)) ≤
    cellRank (freeBits m r - cellBits m r) (a.order i t - k) (p*y m r i)
  /-- The coupling and triangular rank estimate, averaged over cells.
  The explicit error allowance is s τ. -/
  coupling : Overlap.avg (1/2) (cellBits m r)
    (fun k => cellRank (freeBits m r - cellBits m r) (a.order i t - k) (p*a.column i p))
    ≤ a.localRank i p + Signed.slope (a.logOdds i p) * τ m r i

variable {a : Plan m r} {i t : ℕ} {p ε : ℝ}

theorem LocalData.thinned (h : LocalData a i p t ε) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    a.column i p / y m r i * Overlap.avg (1/2) (cellBits m r)
      (fun k => Overlap.rankFloor (p*y m r i) ε
        (Overlap.rate (freeBits m r - cellBits m r) (a.order i t - k)))
    ≤ a.localRank i p + Signed.slope (a.logOdds i p) * τ m r i := by
  have ht := h.margins.τmin
  have hy : 0 < y m r i := by unfold y; positivity
  have hy' : y m r i ≤ 1 := by unfold y; linarith only [h.margins.τmax]
  have hs : Signed.slope (a.logOdds i p) ≤ 1/2 := by
    unfold Signed.slope
    rw [div_le_iff₀ (by positivity)]
    linarith only [Real.exp_le_one_iff.mpr h.contact.2]
  have hx := a.column_nonneg i hp
  have hxy : a.column i p ≤ y m r i := by
    unfold y
    linarith only [h.eligible,mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+τ m r i by positivity)]
  rw [← Overlap.avg_mul]
  apply le_trans _ h.coupling
  apply Overlap.avg_mono (by norm_num) (by norm_num)
  intro k hk
  exact (mul_le_mul_of_nonneg_left (h.independent k hk) (div_nonneg hx hy.le)).trans
    (cell_thin _ _ hp.1 hp.2 hx hxy hy hy')


theorem LocalData.rank_loss (h : LocalData a i p t ε) (hi : i < a.h)
    (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    ((a.state (i+1)).fibers+1) * (a.now i).red p -
      (a.state (i+1)).fibers * (a.after i).red p ≤
      (p - (1+κ m r) * a.loss i) * a.column i p +
        Signed.slope (a.logOdds i p) * τ m r i := by
  have hh := h.margins
  rw [h.supported] at hh ⊢
  obtain ⟨hfree,hcells⟩ := frame_sizes hm hb
  exact Overlap.loss (r:=a.order i t) hcells hfree hh (a.column_nonneg i hp)
    (a.projection i hi hp) (h.thinned hp)

theorem Plan.now_rate (a : Plan m r) (i : ℕ) :
    (a.now i).rate ∈ Set.Icc (0:ℝ) 1 := by
  have hr := (a.corner i).rate_mem
  unfold Plan.now
  cases a.rev i
  · exact hr
  · change 1-(a.state i).rate ∈ Set.Icc (0:ℝ) 1
    exact ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩

theorem LocalData.step (h : LocalData a i p t ε) (hi : i < a.h)
    (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r)
    (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Signed.Step m (M m r) (a.state (i+1)).fibers
      (a.now i).rate (a.after i).rate (a.state i).width (a.state (i+1)).width
      p (a.loss i) (κ m r) (τ m r i) (a.column i p) ((a.now i).red p) ((a.after i).red p) := by
  have hh : ((i+1:ℕ):ℝ) ≤ a.h := by exact_mod_cast hi
  have hL := h.margins.Lpos
  have hbal := h.margins.positive
  have hL' : a.loss i ≤ 1 := by linarith only [h.margins.L_high,hbal]
  have hR := a.now_rate i
  have hk : 0 ≤ κ m r := by unfold κ; positivity
  have hk' : κ m r ≤ 1 := by
    unfold κ
    linarith only [h.margins.low,h.margins.high]
  refine {
    m_min := by exact_mod_cast (show 2 ≤ m by omega)
    M_pos := by unfold M; positivity
    n_min := by rw [a.count]; linarith only [a.h_bound, hh]
    n_max := by rw [a.count]; exact sub_le_self _ (Nat.cast_nonneg _)
    w_pos := h.width_pos
    w'_pos := (RM.width_pos m r).trans_le h.width_floor
    scale := error_scale hm hb i h.width_floor
    τ_pos := by unfold τ; positivity
    τ_max := h.margins.τmax
    rate_bound := abs_le.mpr ⟨by linarith only [hL',hR.1],by linarith only [hL,hR.2]⟩
    gain_min := mul_nonneg hk hL
    gain_max := (mul_le_of_le_one_left hL hk').trans hL'
    rate := ?_
    width := a.width_change i
    contact := h.contact
    coeff := ⟨h.margins.coefficient.1.le, h.margins.coefficient.2⟩
    eligible := h.eligible
    rank := h.rank_loss hi hm hb hp }
  have hv := a.rate_change i
  dsimp only at hv
  rw [a.orientedCount] at hv
  rw [a.count]
  exact hv


/-- The selected density maximizes the gap in the current orientation.
If there is a violation, the local hypotheses are required. -/
def Plan.fiberContact (a : Plan m r) (i : ℕ) : Prop :=
  ∃ p ∈ Set.Icc (0:ℝ) 1,
    (∀ q ∈ Set.Icc (0:ℝ) 1, (a.state i).gap q ≤ (a.now i).gap p) ∧
    (width m r < (a.now i).gap p → ∃ t ε, LocalData a i p t ε)

theorem Plan.contact_of_fiber (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) (h : a.fiberContact i) : a.contact i := by
  obtain ⟨p,hp,hmax,hbad⟩ := h
  refine ⟨p,hp,hmax,fun hv => ?_⟩
  obtain ⟨t,ε,hd⟩ := hbad hv
  exact hd.step hi hm hb hp

end History

/-- Sufficient local and terminal hypotheses for the comparison.
See central_fibers for a construction on the central band. -/
def FiberInput (m r : ℕ) : Prop :=
  ∃ a : History.Plan m r, (∀ i < a.h, a.fiberContact i) ∧
    Signed.ThreePoints (a.state a.h) (width m r)

theorem FiberInput.toThree {m r : ℕ} (h : FiberInput m r)
    (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) : ThreePointInput m r := by
  obtain ⟨a,hs,ht⟩ := h
  exact ⟨a,fun i hi => a.contact_of_fiber i hi hm hb (hs i hi),ht⟩

theorem FiberInput.toComparison {m r : ℕ} (h : FiberInput m r)
    (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) : ComparisonInput m r :=
  (h.toThree hm hb).toComparison

def FiberComparison : Prop :=
  ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, scale m ≤ balance m r → FiberInput m r

theorem comparison_of_fibers (h : FiberComparison) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ r ≤ m, scale m ≤ balance m r → ComparisonInput m r := by
  obtain ⟨m₀,hm₀⟩ := h
  exact ⟨max m₀ (10^24), fun m hm r hr hb =>
    (hm₀ m ((le_max_left _ _).trans hm) r hr hb).toComparison ((le_max_right _ _).trans hm) hb⟩

end RM

