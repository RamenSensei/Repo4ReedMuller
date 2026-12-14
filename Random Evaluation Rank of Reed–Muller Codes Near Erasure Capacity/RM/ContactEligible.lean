import RM.ContactPrefix

/-! Derivative averaging over fibers and a lower bound on the number of eligible labels. -/
namespace RM.History
open Finset Signed Support
noncomputable section

namespace Contact

theorem markov_good {E : Type} (S : Finset E) (x : E → ℝ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx : ∀ j ∈ S, 0 ≤ x j) (h : ∑ j ∈ S, x j = S.card * s) :
    t / (1+t) * S.card ≤ ((S.filter fun j => x j ≤ (1+t)*s).card : ℝ) := by
  let c := (1+t)*s
  have hc : 0 < c := mul_pos (by positivity) hs
  have hl : ∑ j ∈ S, (c - (if x j ≤ c then c else 0)) ≤ ∑ j ∈ S, x j := by
    refine sum_le_sum fun j hj => ?_
    split
    · rw [sub_self]; exact hx j hj
    · rw [sub_zero]
      exact le_of_not_ge (by assumption)
  rw [h,sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hl
  have hh : 0 < 1+t := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hh]
  apply le_of_mul_le_mul_right _ hs
  change _ ≤ ((S.filter fun j => x j ≤ c).card : ℝ) * (1+t) * s
  unfold c at hl ⊢
  linarith only [hl]

end Contact

namespace Plan
variable {m r : ℕ} {a b : Plan m r} {i : ℕ} {p : ℝ}

theorem site_nonneg (a : Plan m r) (i : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) (x : Point m) :
    0 ≤ a.site i p x := by
  rw [Plan.site, ← Mask.total (a.live i) p 0]
  exact avg_mono _ hp.1 hp.2 (fun _ => by unfold Plan.spanned; split <;> norm_num)

theorem site_present (a : Plan m r) (i : ℕ) (p : ℝ)
    {x : Point m} (hx : x ∈ a.live i) :
    avg (a.live i) p (Dependency.flag a i x) = p * a.site i p x := by
  let f := fun O => if a.orientedRank i (insert x O) = a.orientedRank i O
       then (1:ℝ) else 0
  have he : Dependency.flag a i x = fun O => if x ∈ O then f (O.erase x) else 0 := by
    funext O
    by_cases hj : x ∈ O
    · simp only [Dependency.flag, Plan.dependencies, mem_filter, hj, true_and, if_true,
        f, insert_erase hj]
      have hh : a.orientedRank i (O.erase x) = a.orientedRank i O ↔
          a.orientedRank i O = a.orientedRank i (O.erase x) := eq_comm
      simp only [hh]
    · simp [Dependency.flag, Plan.dependencies, hj]
  rw [he, Mask.present _ x hx]
  rfl

theorem site_constant (a : Plan m r) (i : ℕ) (hp : 0 < p)
    {x y : Point m} (hx : x ∈ a.live i) (hy : y ∈ a.live i) (h : label r x = label r y) :
    a.site i p x = a.site i p y := by
  apply mul_left_cancel₀ hp.ne'
  rw [← a.site_present i p hx, ← a.site_present i p hy]
  exact Dependency.equal_means a i p h

theorem site_sum (a : Plan m r) (i : ℕ) (hi : i < a.h) (hp : 0 < p) :
    ∑ x ∈ a.live i, a.site i p x =
      N (freeBits m r) * ∑ z ∈ a.labels i, a.site i p z := by
  have hh : ∀ x ∈ a.live i, label r x ∈ a.labels i := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hh, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hl,he⟩ := (a.mem_labels i z).mp hz
  have hc : ∀ x ∈ (a.live i).filter (fun x => label r x = z),
      a.site i p x = a.site i p z := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact a.site_constant i hp h₁ hl (h₂.trans he.symm)
  rw [sum_congr rfl hc, sum_const, nsmul_eq_mul, a.label_size i hi z hz]

theorem derivative_sum (a : Plan m r) (i : ℕ) (hi : i < a.h) (hp : 0 < p) :
    ∑ z ∈ a.labels i, a.site i p z = (a.labels i).card * deriv (a.now i).red p := by
  have hh := (a.red_deriv i hi.le p).deriv
  rw [eq_div_iff (a.live_pos i hi.le).ne', a.site_sum i hi hp, a.card_labels_mul i hi,
    Nat.cast_mul] at hh
  apply mul_left_cancel₀ (N_pos_cast (freeBits m r)).ne'
  rw [← hh]
  ring

def eligible (a : Plan m r) (i : ℕ) (p : ℝ) :=
  (a.labels i).filter fun z =>
    a.site i p z ≤ (1+τ m r i)*Signed.slope (a.logOdds i p)

/-- Markov's inequality at any violating maximum in the selected orientation. -/
theorem Tangency.eligible (h : a.Tangency i p) (hi : i < a.h) :
    τ m r i / (1+τ m r i) * (a.labels i).card ≤ ((a.eligible i p).card : ℝ) := by
  apply Contact.markov_good _ _ (slope_pos _) (show 0 < τ m r i by unfold τ; positivity)
  · exact fun z _ => a.site_nonneg i (Set.Ioo_subset_Icc_self h.interior) z
  · rw [a.derivative_sum i hi h.interior.1, h.derivative]

theorem Prefix.tangency (h : a.Prefix b i) (hr : a.rev i = b.rev i)
    (hp : a.Tangency i p) : b.Tangency i p := by
  refine ⟨hp.interior,?_,?_,?_,?_,?_⟩
  · rw [← h.logOdds hr, ← h.now hr]
    exact hp.derivative
  · rw [← h.logOdds hr]
    exact hp.tangent
  · rw [← h.logOdds hr]
    exact hp.contact
  · rw [← h.logOdds hr]
    exact hp.half
  · rw [← h.logOdds hr, ← h.now hr, ← h.state]
    exact hp.curvature


/-- The selected next action is tested before exposing any mask. -/
structure Candidate (a : Plan m r) (i : ℕ) (p : ℝ) : Prop where
  maximizer : a.Maximizer i p
  violating : width m r < (a.now i).gap p →
    a.Tangency i p ∧ a.column i p ≤ (1+τ m r i)*Signed.slope (a.logOdds i p)

theorem Candidate.fiberContact (h : a.Candidate i p)
    (hdata : width m r < (a.now i).gap p → a.Tangency i p →
      a.column i p ≤ (1+τ m r i)*Signed.slope (a.logOdds i p) →
      ∃ t ε, LocalData a i p t ε) : a.fiberContact i :=
  ⟨p,h.maximizer.mem,h.maximizer.bound,
    fun hv => hdata hv (h.violating hv).1 (h.violating hv).2⟩

/-- A common density and orientation work for all labels in the selected set.
For each such label the plan can be completed without changing any past action. -/
theorem candidates (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (hw : 0 < (a.state i).width) :
    ∃ (d : Bool) (p : ℝ) (G : Finset (Point m)),
      G ⊆ a.labels i ∧ τ m r i / (1+τ m r i) * (M m r - i) ≤ (G.card : ℝ) ∧
      ∀ z ∈ G, ∃ b : Plan m r,
        a.Prefix b i ∧ b.rev i = d ∧ b.target i = z ∧ b.Candidate i p := by
  obtain ⟨d,p,hm⟩ := a.maximizing_side i hi.le hw
  let c := a.face i d
  have hc : a.Prefix c i := a.face_prefix i d
  have hic : i < c.h := hi
  have hwc : 0 < (c.state i).width := hc.state ▸ hw
  suffices hh : ∃ G : Finset (Point m), G ⊆ c.labels i ∧
      τ m r i / (1+τ m r i) * (c.labels i).card ≤ (G.card : ℝ) ∧
      (width m r < (c.now i).gap p → G ⊆ c.eligible i p) by
    obtain ⟨G,hG,hcard,hel⟩ := hh
    refine ⟨d,p,G,by rwa [hc.labels],by rwa [← c.card_labels i hic],?_⟩
    intro z hz
    let b := c.retarget i hic z (hG hz)
    have hcb : c.Prefix b i := c.retarget_prefix i hic z (hG hz)
    have hr : c.rev i = b.rev i := rfl
    have htarget : b.target i = z := c.retarget_target i hic z (hG hz)
    refine ⟨b,hc.trans hcb,a.face_rev i d,htarget,hcb.maximizer hr hm,?_⟩
    intro hv
    rw [← hcb.now hr] at hv
    refine ⟨hcb.tangency hr (hm.tangency hic.le hwc hv),?_⟩
    rw [← b.site_target,htarget,← hcb.site hr,← hcb.logOdds hr]
    exact (mem_filter.mp (hel hv hz)).2
  by_cases hv : width m r < (c.now i).gap p
  · have hh := hm.tangency hic.le hwc hv
    exact ⟨c.eligible i p, filter_subset _ _,hh.eligible hic, fun _ => Subset.refl _⟩
  · refine ⟨c.labels i,Subset.refl _,?_,fun h => False.elim (hv h)⟩
    have ht : 0 < τ m r i := by unfold τ; positivity
    exact mul_le_of_le_one_left (Nat.cast_nonneg _)
      ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one))

/-- The next choice can additionally avoid any specified small exceptional set. -/
theorem choose_avoiding (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (hw : 0 < (a.state i).width) (B : Finset (Point m))
    (hB : (B.card : ℝ) < τ m r i / (1+τ m r i) * (M m r - i)) :
    ∃ (b : Plan m r) (p : ℝ),
      a.Prefix b i ∧ b.target i ∉ B ∧ b.Candidate i p := by
  obtain ⟨_,p,G,_,hg,he⟩ := a.candidates i hi hw
  have hn : ¬ G ⊆ B := by
    intro hs
    have h : (G.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card hs
    exact (not_lt.mpr h) (hB.trans_le hg)
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hn
  obtain ⟨b,hb,_,hbt,hc⟩ := he z hz
  exact ⟨b,p,hb,by rwa [hbt],hc⟩

end Plan
end
end RM.History
