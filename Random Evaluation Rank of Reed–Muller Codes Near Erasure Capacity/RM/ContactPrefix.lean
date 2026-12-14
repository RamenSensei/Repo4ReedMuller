import RM.ContactMax

/-! Prefix-preserving choices of orientation and surviving label. -/
namespace RM.History
open Finset Signed
noncomputable section

namespace Plan
variable {m r : ℕ} {a b c : Plan m r} {i j : ℕ}

/-- The two deletion plans agree on every deletion before step i. -/
def Prefix (a b : Plan m r) (i : ℕ) : Prop :=
  ∀ j < i, a.target j = b.target j ∧ a.rev j = b.rev j

theorem Prefix.refl (a : Plan m r) (i : ℕ) : a.Prefix a i :=
  fun _ _ => ⟨rfl,rfl⟩

theorem Prefix.symm (h : a.Prefix b i) : b.Prefix a i :=
  fun k hk => ⟨(h k hk).1.symm,(h k hk).2.symm⟩

theorem Prefix.trans (h : a.Prefix b i) (h' : b.Prefix c i) : a.Prefix c i :=
  fun k hk => ⟨(h k hk).1.trans (h' k hk).1,(h k hk).2.trans (h' k hk).2⟩

theorem Prefix.take (h : a.Prefix b i) (hj : j ≤ i) : a.Prefix b j :=
  fun k hk => h k (hk.trans_le hj)

theorem Prefix.live (h : a.Prefix b i) : a.live i = b.live i := by
  ext x
  simp only [Plan.live, mem_filter, mem_univ, true_and]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [(h j (mem_range.mp hj)).1]

theorem Prefix.zeros (h : a.Prefix b i) : a.zeros i = b.zeros i := by
  ext x
  simp only [Plan.zeros, mem_filter, mem_univ, true_and]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [(h j (mem_range.mp hj)).1, (h j (mem_range.mp hj)).2]

theorem Prefix.base (h : a.Prefix b i) : a.base i = b.base i := by
  unfold Plan.base
  rw [h.zeros,h.live]

theorem Prefix.loss (h : a.Prefix b i) (hj : j < i) : a.loss j = b.loss j := by
  unfold Plan.loss
  rw [(h.take hj.le).base,(h.take hj).base,(h j hj).2]

theorem Prefix.state (h : a.Prefix b i) : a.state i = b.state i := by
  unfold Plan.state
  have he := sum_congr (s₁:=range i) rfl (fun j hj => show
    κ m r * a.loss j / (100*m) - 8 * τ m r j =
    κ m r * b.loss j / (100*m) - 8 * τ m r j by rw [h.loss (mem_range.mp hj)])
  rw [h.base,he]

theorem Prefix.now (h : a.Prefix b i) (hr : a.rev i = b.rev i) :
    a.now i = b.now i := by
  rw [Plan.now, Plan.now, h.state, hr]

theorem Prefix.logOdds (h : a.Prefix b i) (hr : a.rev i = b.rev i) (p : ℝ) :
    a.logOdds i p = b.logOdds i p := by
  rw [Plan.logOdds, Plan.logOdds, h.now hr, h.state]

theorem Prefix.rank (h : a.Prefix b i) (hr : a.rev i = b.rev i) :
    a.orientedRank i = b.orientedRank i := by
  funext O
  unfold Plan.orientedRank
  rw [h.zeros,h.live,hr]

theorem Prefix.site (h : a.Prefix b i) (hr : a.rev i = b.rev i) (p : ℝ) (x : Point m) :
    a.site i p x = b.site i p x := by
  unfold Plan.site Plan.spanned
  rw [h.live,h.rank hr]

theorem Prefix.column (h : a.Prefix b i) (hj : j < i) (p : ℝ) :
    a.column j p = b.column j p := by
  rw [← a.site_target, ← b.site_target, (h.take hj.le).site (h j hj).2, (h j hj).1]

theorem Prefix.contact (h : a.Prefix b i) (hj : j < i) (hc : a.contact j) :
    b.contact j := by
  unfold Plan.contact at hc ⊢
  simp only [(h.take hj.le).state,(h.take hj).state,(h j hj).2,
    h.loss hj,h.column hj] at hc
  exact hc

/-- Pick either side of the current code while preserving the previous deletions. -/
def face (a : Plan m r) (i : ℕ) (d : Bool) : Plan m r :=
  { a with rev := Function.update a.rev i d }

theorem face_prefix (a : Plan m r) (i : ℕ) (d : Bool) : a.Prefix (a.face i d) i := by
  intro j hj
  simp [face,hj.ne]

@[simp] theorem face_rev (a : Plan m r) (i : ℕ) (d : Bool) : (a.face i d).rev i = d :=
  Function.update_self _ _ _

theorem face_now (a : Plan m r) (i : ℕ) (d : Bool) :
    (a.face i d).now i = (a.state i).orient d := by
  rw [Plan.now, ← (a.face_prefix i d).state, a.face_rev]

/-- Every surviving label is represented by its canonical point. -/
def labels (a : Plan m r) (i : ℕ) : Finset (Point m) :=
  (a.live i).image (label r)

theorem label_label (r : ℕ) (x : Point m) : label r (label r x) = label r x := by
  ext
  simp [label]

theorem mem_labels (a : Plan m r) (i : ℕ) (z : Point m) :
    z ∈ a.labels i ↔ z ∈ a.live i ∧ label r z = z := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact ⟨mem_filter.mpr ⟨mem_univ _, by rw [label_label]; exact (mem_filter.mp hu).2⟩,
      label_label r u⟩
  · exact fun h => mem_image.mpr ⟨z,h.1,h.2⟩

theorem Prefix.labels (h : a.Prefix b i) : a.labels i = b.labels i := by
  rw [Plan.labels,Plan.labels,h.live]

/-- Exchange two canonical labels in the continuation. This keeps the list injective
even when the new label already occurred later in the plan. -/
def retarget (a : Plan m r) (i : ℕ) (hi : i < a.h) (z : Point m) (hz : z ∈ a.labels i) :
    Plan m r :=
  { a with
    target := fun j => Equiv.swap (a.target i) z (a.target j)
    canonical := by
      intro j hj
      by_cases h₁ : a.target j = a.target i
      · rw [h₁,Equiv.swap_apply_left]
        exact ((a.mem_labels i z).mp hz).2
      by_cases h₂ : a.target j = z
      · rw [h₂,Equiv.swap_apply_right]
        exact a.canonical i hi
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      exact a.canonical j hj
    injective := fun _ hx _ hy he => a.injective hx hy ((Equiv.swap _ _).injective he) }

theorem retarget_prefix (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (z : Point m) (hz : z ∈ a.labels i) : a.Prefix (a.retarget i hi z hz) i := by
  intro j hj
  obtain ⟨hl,he⟩ := (a.mem_labels i z).mp hz
  have hn := (mem_filter.mp hl).2 j (mem_range.mpr hj)
  rw [he] at hn
  have hj' : a.target j ≠ a.target i := fun h => hj.ne (a.injective (hj.trans hi) hi h)
  exact ⟨(Equiv.swap_apply_of_ne_of_ne hj' hn.symm).symm,rfl⟩

@[simp] theorem retarget_target (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (z : Point m) (hz : z ∈ a.labels i) :
    (a.retarget i hi z hz).target i = z := Equiv.swap_apply_left _ _

theorem label_size (a : Plan m r) (i : ℕ) (hi : i < a.h) (z : Point m)
    (hz : z ∈ a.labels i) :
    ((a.live i).filter fun x => label r x = z).card = N (freeBits m r) := by
  have hh := (a.retarget i hi z hz).card_fiber i hi
  rw [Plan.fiber, ← (a.retarget_prefix i hi z hz).live, a.retarget_target] at hh
  exact hh


theorem card_labels_mul (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    (a.live i).card = (a.labels i).card * N (freeBits m r) := by
  have hh : Set.MapsTo (label r) (a.live i : Set (Point m)) (a.labels i : Set (Point m)) :=
    fun _ hx => mem_image_of_mem _ hx
  rw [card_eq_sum_card_fiberwise hh, sum_congr rfl (a.label_size i hi),
    sum_const, smul_eq_mul]

theorem card_labels (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    ((a.labels i).card : ℝ) = M m r - i := by
  apply mul_right_cancel₀ (N_pos_cast (freeBits m r)).ne'
  rw [← Nat.cast_mul, ← a.card_labels_mul i hi, a.card_live i hi.le, a.count]

/-- Selection of a maximizing density in the orientation with density at most rate. -/
structure Maximizer (a : Plan m r) (i : ℕ) (p : ℝ) : Prop where
  mem : p ∈ Set.Icc (0:ℝ) 1
  bound : ∀ q ∈ Set.Icc (0:ℝ) 1, (a.state i).gap q ≤ (a.now i).gap p
  oriented : IsMaxOn (a.now i).gap (Set.Icc (0:ℝ) 1) p
  side : p ≤ (a.now i).rate

theorem Prefix.maximizer {p : ℝ} (h : a.Prefix b i) (hr : a.rev i = b.rev i)
    (hp : a.Maximizer i p) : b.Maximizer i p := by
  refine ⟨hp.mem,?_,?_,?_⟩
  · rw [← h.state, ← h.now hr]
    exact hp.bound
  · rw [← h.now hr]
    exact hp.oriented
  · rw [← h.now hr]
    exact hp.side

theorem Maximizer.tangency {p : ℝ} (h : a.Maximizer i p) (hi : i ≤ a.h)
    (hw : 0 < (a.state i).width) (hv : width m r < (a.now i).gap p) :
    a.Tangency i p := a.tangency i hi hw h.mem h.oriented h.side hv

theorem maximizing_side (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) (hw : 0 < (a.state i).width) :
    ∃ (d : Bool) (p : ℝ), (a.face i d).Maximizer i p := by
  have hc : Continuous (a.state i).gap := by
    have hw' : 0 < ((a.face i false).state i).width := by
      rwa [← (a.face_prefix i false).state]
    have hh : Continuous ((a.face i false).now i).gap := continuous_iff_continuousAt.mpr
      fun p => ((a.face i false).gap_deriv i hi hw' p).continuousAt
    rw [a.face_now] at hh
    exact hh
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) hc.continuousOn
  by_cases hr : p ≤ (a.state i).rate
  · refine ⟨false,p,hp,?_,?_,?_⟩
    · rw [← (a.face_prefix i false).state, a.face_now]
      exact fun _ h => hmax h
    · rw [a.face_now]
      exact hmax
    · rw [a.face_now]
      exact hr
  have hd : ((a.face i true).now i).gap (1-p) = (a.state i).gap p := by
    rw [a.face_now]
    exact dual_gap _ hw _
  refine ⟨true,1-p,⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩,?_,?_,?_⟩
  · rw [← (a.face_prefix i true).state, hd]
    exact fun _ h => hmax h
  · intro q hq
    have hq' : 1-q ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hq.2,sub_le_self _ hq.1⟩
    have h := dual_gap _ hw (1-q)
    rw [sub_sub_cancel] at h
    rw [hd,a.face_now]
    exact h.trans_le (hmax hq')
  · rw [a.face_now]
    exact sub_le_sub_left (le_of_not_ge hr) _

end Plan
end
end RM.History
