import RM.FiberRank

/-! Allowed labels for the code supported on the selected fiber. -/
namespace RM.History
open Finset FiberProduct
noncomputable section

variable {m r : ℕ}

theorem label_front (hb : labelBits m r ≤ m) (u : Point m) :
    label r u = (front hb u).image (Fin.castLE hb) := by
  ext i
  constructor
  · intro h
    obtain ⟨hu,hi⟩ := mem_filter.mp h
    let j : Fin (labelBits m r) := ⟨i.val,hi⟩
    have he : Fin.castLE hb j = i := Fin.ext rfl
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hu⟩,he⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hj).2,j.isLt⟩

theorem Plan.front_iff (a : Plan m r) (j : ℕ) (hj : j < a.h) (u : Point m) :
    front a.bits u = a.outer j ↔ label r u = a.target j := by
  change front a.bits u = front a.bits (a.target j) ↔ _
  have he (v : Point m) : front a.bits (label r v) = front a.bits v := by
    ext k
    simp only [front,mem_filter,label,mem_univ,true_and]
    exact and_iff_left k.isLt
  constructor
  · intro h
    rw [label_front a.bits,h,← label_front a.bits,a.canonical j hj]
  · intro h
    rw [← h,he]

/-- At step i the selected label and all previous punctures in the
current orientation may carry a nonzero component of a lift. -/
def Plan.allowed (a : Plan m r) (i : ℕ) (x : Point (labelBits m r)) : Prop :=
  x = a.outer i ∨ ∃ j < i, a.rev j = a.rev i ∧ x = a.outer j

theorem Plan.outerLift_iff (a : Plan m r) (i t : ℕ) :
    a.outerLift i t ↔ witness (a.allowed i) (a.outer i) t := by
  constructor
  · rintro ⟨g,hg,hz⟩
    exact ⟨eval g,Pivotal.mem_rm.mpr ⟨g,rfl⟩,hg,hz⟩
  · rintro ⟨w,hw,hg,hz⟩
    obtain ⟨g,rfl⟩ := Pivotal.mem_rm.mp hw
    exact ⟨g,hg,hz⟩

theorem Plan.firstOrder_exists (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    ∃ t, a.firstOrder i t := by
  have hx : a.allowed i (a.outer i) :=
    Or.inl ((a.front_iff i hi (a.target i)).mpr (a.canonical i hi))
  obtain ⟨t,⟨ht,hl⟩,hb⟩ := first_exists _ _ hx
  exact ⟨t,(a.outerLift_iff _ _).mpr ht,
    fun j hj hh => hl j hj ((a.outerLift_iff _ _).mp hh),hb⟩

theorem Plan.firstOrder_first (a : Plan m r) (i : ℕ) {t : ℕ} (ht : a.firstOrder i t) :
    first (a.allowed i) (a.outer i) t :=
  ⟨(a.outerLift_iff _ _).mp ht.1,
    fun j hj hh => ht.2.1 j hj ((a.outerLift_iff _ _).mpr hh)⟩

theorem Plan.allowed_iff (a : Plan m r) (i : ℕ) (hi : i < a.h) (u : Point m) :
    a.allowed i (front a.bits u) ↔ u ∈ a.fiber i ∨
      ∃ j < i, a.rev j = a.rev i ∧ label r u = a.target j := by
  unfold Plan.allowed
  rw [a.front_iff i hi,a.mem_fiber_iff i hi]
  apply or_congr_right
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  rw [a.front_iff j (hj.trans hi)]

def Plan.forbidden (a : Plan m r) (i : ℕ) : Finset (Point m) :=
  if a.rev i then (a.zeros i ∪ a.fiber i)ᶜ else a.zeros i ∪ (a.live i \ a.fiber i)

theorem Plan.zeros_exclusive (a : Plan m r) (i : ℕ) {u : Point m}
    (hu : u ∈ a.zeros i) (hl : u ∈ a.live i) : False := by
  obtain ⟨j,hj,_,he⟩ := (mem_filter.mp hu).2
  exact (mem_filter.mp hl).2 j hj he

theorem Plan.forbidden_iff (a : Plan m r) (i : ℕ) (hi : i < a.h) (u : Point m) :
    u ∈ a.forbidden i ↔ ¬a.allowed i (front a.bits u) := by
  rw [Plan.forbidden,a.allowed_iff i hi]
  have hz : u ∈ a.zeros i ↔ ∃ j < i, a.rev j = true ∧ label r u = a.target j := by
    simp only [Plan.zeros,mem_filter,mem_univ,true_and,mem_range]
  cases hr : a.rev i
  · simp only [Bool.false_eq_true,if_false,mem_union,mem_sdiff,not_or]
    constructor
    · rintro (hu|⟨hl,hf⟩)
      · refine ⟨fun hf => a.zeros_exclusive i hu (mem_filter.mp hf).1,?_⟩
        obtain ⟨j,hj,hj',he⟩ := hz.mp hu
        rintro ⟨k,hk,hk',he'⟩
        have h : j = k := a.injective (hj.trans hi) (hk.trans hi) (he.symm.trans he')
        rw [h,hk'] at hj'
        contradiction
      · refine ⟨hf,?_⟩
        rintro ⟨j,hj,_,he⟩
        exact (mem_filter.mp hl).2 j (mem_range.mpr hj) he
    · rintro ⟨hf,hp⟩
      by_cases hu : u ∈ a.zeros i
      · exact Or.inl hu
      refine Or.inr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hf⟩
      intro j hj he
      cases h : a.rev j
      · exact hp ⟨j,mem_range.mp hj,h,he⟩
      · exact hu (hz.mpr ⟨j,mem_range.mp hj,h,he⟩)
  · simp only [if_true,mem_compl,mem_union,hz,or_comm]

/-- The mask on the selected fiber expressed in free coordinates. -/
def Plan.freeMask (a : Plan m r) (i : ℕ) (O : Finset (Point m)) :=
  (O ∩ a.fiber i).image (back (labelBits m r))

theorem Plan.freeMask_image (a : Plan m r) (i : ℕ) (hi : i < a.h) (O : Finset (Point m)) :
    (a.freeMask i O).image (join a.bits (a.outer i)) = O ∩ a.fiber i := by
  have he (u : Point m) (hu : u ∈ O ∩ a.fiber i) :
      join a.bits (a.outer i) (back (labelBits m r) u) = u := by
    have hl := (a.mem_fiber_iff i hi u).mp (mem_inter.mp hu).2
    rw [← (a.front_iff i hi u).mpr hl,join_proj]
  unfold Plan.freeMask
  rw [image_image]
  exact (image_congr (g:=id) he).trans image_id

theorem Plan.freeMask_univ (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    a.freeMask i univ = univ := by
  apply eq_univ_of_forall
  intro y
  let u := join a.bits (a.outer i) y
  have hu : u ∈ a.fiber i := by
    rw [a.mem_fiber_iff i hi,← a.front_iff i hi]
    exact front_join _ _ _
  exact mem_image.mpr ⟨u,mem_inter.mpr ⟨mem_univ _,hu⟩,back_join _ _ _⟩

end
end RM.History
