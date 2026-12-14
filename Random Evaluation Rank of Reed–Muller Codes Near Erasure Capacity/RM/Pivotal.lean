import RM.Code

/-!
Pivotal bounds for residual codewords and the closure under the raised dual.
The bias and the probability law do not enter these statements. They hold for
every fixed observation mask. A point of a binary cube is given by its support.
-/

namespace RM.Pivotal

open Finset
noncomputable section

variable {E : Type*} [Fintype E] {m r t : ℕ}

def supp (w : E → Bit) : Finset E := univ.filter (fun x => w x ≠ 0)

@[simp] theorem mem_supp {x : E} {w : E → Bit} : x ∈ supp w ↔ w x ≠ 0 := by
  simp [supp]

/-- Orthogonality to every monomial of degree strictly below t. -/
def moments (p : E → Point m) (t : ℕ) (w : E → Bit) : Prop :=
  ∀ I : Point m, I.card < t → (∑ x, if I ⊆ p x then w x else 0) = 0

/-- A nonzero word with zero constant moment meets both sides of some
    coordinate split. -/
private theorem split_exists (p : E → Point m) (hp : Function.Injective p)
    (w : E → Bit) (hw : ∃ x, w x ≠ 0) (hz : ∑ x, w x = 0) :
    ∃ i : Fin m, (∃ x, w x ≠ 0 ∧ i ∈ p x) ∧ (∃ y, w y ≠ 0 ∧ i ∉ p y) := by
  obtain ⟨x, hx⟩ := hw
  obtain ⟨y, hy, hxy⟩ : ∃ y, w y ≠ 0 ∧ y ≠ x := by
    by_contra he
    have hh : ∑ z, w z = w x := sum_eq_single_of_mem x (mem_univ _) (by
      intro y _ hne
      by_contra h
      exact he ⟨y,h,hne⟩)
    exact hx (hh.symm.trans hz)
  by_cases h : p x ⊆ p y
  · have hh : ¬ p y ⊆ p x := fun h' => hxy (hp (Subset.antisymm h' h))
    obtain ⟨i,hi,hni⟩ := not_subset.mp hh
    exact ⟨i,⟨y,hy,hi⟩,x,hx,hni⟩
  · obtain ⟨i,hi,hni⟩ := not_subset.mp h
    exact ⟨i,⟨x,hx,hi⟩,y,hy,hni⟩

/-- A dual distance bound on any subset of the cube. For t > m it implies
    that the orthogonal space is zero. -/
theorem dual_weight (p : E → Point m) (hp : Function.Injective p)
    (t : ℕ) (w : E → Bit) (hw : ∃ x, w x ≠ 0) (hz : moments p t w) :
    2 ^ t ≤ (supp w).card := by
  induction t generalizing w with
  | zero =>
    obtain ⟨x,hx⟩ := hw
    exact card_pos.mpr ⟨x,mem_supp.mpr hx⟩
  | succ t ih =>
    have h0 : ∑ x, w x = 0 := by simpa using hz ∅ (by simp)
    obtain ⟨i,⟨x,hx,hix⟩,y,hy,hiy⟩ := split_exists p hp w hw h0
    let a : E → Bit := fun z => if i ∈ p z then w z else 0
    let b : E → Bit := fun z => w z - a z
    have ha : moments p t a := by
      intro I hI
      have h' : (insert i I).card < t+1 := by
        have := card_insert_le i I
        omega
      refine Eq.trans ?_ (hz (insert i I) h')
      refine sum_congr rfl fun z _ => ?_
      by_cases hi : i ∈ p z <;> simp [a,insert_subset_iff,hi]
    have hb : moments p t b := by
      intro I hI
      have hs := congrArg₂ (fun u v : Bit => u-v) (hz I (by omega)) (ha I hI)
      rw [← sum_sub_distrib, sub_zero] at hs
      refine Eq.trans ?_ hs
      refine sum_congr rfl fun z _ => ?_
      by_cases h : I ⊆ p z <;> simp [b,h]
    have h₁ := ih a ⟨x,by simp [a,hix,hx]⟩ ha
    have h₂ := ih b ⟨y,by simp [b,a,hiy,hy]⟩ hb
    have e₁ : supp a = (supp w).filter (fun z => i ∈ p z) := by
      ext z
      by_cases h : i ∈ p z <;> simp [a,h]
    have e₂ : supp b = (supp w).filter (fun z => i ∉ p z) := by
      ext z
      by_cases h : i ∈ p z <;> simp [a,b,h]
    have e : (supp a).card + (supp b).card = (supp w).card := by
      rw [e₁,e₂]
      exact card_filter_add_card_filter_not _
    rw [pow_succ]
    omega

abbrev Code (E : Type*) := Submodule Bit (E → Bit)

/-- The residual code consists of all words vanishing on the observations. -/
def residual (H : Code E) (O : Finset E) (w : E → Bit) : Prop :=
  w ∈ H ∧ ∀ z ∈ O, w z = 0

def active (H : Code E) (O : Finset E) (x : E) : Prop :=
  ∃ w, residual H O w ∧ w x ≠ 0

def checkWord (H : Code E) (b : E → Bit) : Prop :=
  ∀ w ∈ H, (∑ z, b z * w z) = 0

/-- Dual characterization of membership of a column in the span on the
    residual support. The quantifier runs over all checks of Hplus. -/
def mark (H Hplus : Code E) (i : E) (O : Finset E) : Prop :=
  ∀ b, checkWord Hplus b → (∀ x, active H O x → b x = 0) → b i = 0

theorem active_mark {H Hplus : Code E} {O : Finset E} {i : E} (h : active H O i) :
    mark H Hplus i O := fun _ _ hb => hb i h

theorem mark_anti (H Hplus : Code E) (i : E) {S T : Finset E} (h : S ⊆ T)
    (ht : mark H Hplus i T) : mark H Hplus i S := by
  intro b hb hS
  refine ht b hb ?_
  rintro x ⟨w,⟨hw,hwT⟩,hx⟩
  exact hS x ⟨w,⟨hw,fun z hz => hwT z (h hz)⟩,hx⟩

private theorem bit_one (a : Bit) (h : a ≠ 0) : a = 1 :=
  (show ∀ z : Bit, z ≠ 0 → z = 1 by decide) a h

variable [DecidableEq E]

def pivots (A : Finset E → Prop) (O : Finset E) : Finset E := by
  classical
  exact univ.filter (fun x => x ∉ O ∧ A O ∧ ¬ A (insert x O))

@[simp] theorem mem_pivots {A : Finset E → Prop} {O : Finset E} {x : E} :
    x ∈ pivots A O ↔ x ∉ O ∧ A O ∧ ¬ A (insert x O) := by
  classical
  simp [pivots]

variable {H Hplus : Code E} {O : Finset E} {u x : E}

omit [Fintype E] in
/-- Exactly the active coordinates with the same residual functional as u
    disappear when u is inserted. -/
theorem lost_iff (hx : active H O x) :
    ¬ active H (insert u O) x ↔ ∀ v, residual H O v → v x = v u := by
  have aux : ∀ v, residual H O v → v u = 0 → residual H (insert u O) v := by
    rintro v ⟨hv, hvO⟩ h
    refine ⟨hv, ?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact h
    · exact hvO z hz
  constructor
  · intro hn
    have kill : ∀ w, residual H O w → w u = 0 → w x = 0 := by
      intro w hw hu
      by_contra ht
      exact hn ⟨w, aux w hw hu, ht⟩
    obtain ⟨w,hw,hwx⟩ := hx
    have hu := bit_one (w u) (fun h => hwx (kill w hw h))
    have hx' := bit_one _ hwx
    intro v hv
    have hr : residual H O (v - v u • w) := by
      refine ⟨H.sub_mem hv.1 (H.smul_mem _ hw.1), ?_⟩
      intro z hz
      simp [hv.2 z hz, hw.2 z hz]
    have h := kill _ hr (by simp [hu])
    simpa [hx',sub_eq_zero] using h
  · rintro he ⟨w,hw,hx'⟩
    have hr : residual H O w := ⟨hw.1,fun z hz => hw.2 z (mem_insert_of_mem hz)⟩
    exact hx' ((he w hr).trans (hw.2 u (mem_insert_self _ _)))

omit [Fintype E] in
theorem same_residual (he : ∀ v, residual H O v → v x = v u) (z : E) :
    active H (insert x O) z ↔ active H (insert u O) z := by
  have hr : ∀ (v : E → Bit) (y : E), residual H (insert y O) v ↔
      residual H O v ∧ v y = 0 := by
    intro v y
    simp only [residual, forall_mem_insert, and_left_comm, and_comm]
  unfold active
  refine exists_congr fun v => and_congr_left' ?_
  rw [hr,hr]
  exact and_congr_right (fun hv => by rw [he v hv])

theorem lost_pivotal {i : E} (hu : u ∈ pivots (mark H Hplus i) O)
    (hx : active H O x) (hnew : ¬ active H (insert u O) x) :
    x ∈ pivots (mark H Hplus i) O := by
  obtain ⟨_,hmark,hnot⟩ := mem_pivots.mp hu
  obtain ⟨w,hw,hwx⟩ := hx
  refine mem_pivots.mpr ⟨fun h => hwx (hw.2 x h), hmark, fun hh => hnot ?_⟩
  intro b hb hz
  exact hh b hb (fun z hz' => hz z ((same_residual ((lost_iff ⟨w,hw,hwx⟩).mp hnew) z).mp hz'))


/-- Multiplication by a square-free monomial on the ambient cube. -/
def restrictMono (p : E → Point m) (I : Point m) (w : E → Bit) : E → Bit :=
  fun x => if I ⊆ p x then w x else 0

/-- The mask-wise lower bound from Lemma 3. Its only algebraic condition
    is closure of the code under multiplication into the enlarged code. -/
theorem mark_pivots (p : E → Point m) (hp : Function.Injective p)
    (t : ℕ) (hprod : ∀ w ∈ H, ∀ I : Point m, I.card ≤ t → restrictMono p I w ∈ Hplus)
    (O : Finset E) (i : E) :
    (pivots (mark H Hplus i) O).card = 0 ∨
    2 ^ (t+1) ≤ (pivots (mark H Hplus i) O).card := by
  classical
  by_cases hn : (pivots (mark H Hplus i) O).card = 0
  · exact Or.inl hn
  right
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨_,hg,hg'⟩ := mem_pivots.mp hu
  unfold mark at hg'
  push Not at hg'
  obtain ⟨b,hb,hbnew,hbi⟩ := hg'
  obtain ⟨x, ⟨w, hw, hwx⟩, hbx⟩ : ∃ x, active H O x ∧ b x ≠ 0 := by
    by_contra ht
    apply hbi
    apply hg b hb
    intro x hx
    by_contra h
    exact ht ⟨x,hx,h⟩
  let c : E → Bit := fun z => b z * w z
  have hc : moments p (t+1) c := by
    intro I hI
    refine Eq.trans ?_ (hb _ (hprod w hw.1 I (Nat.le_of_lt_succ hI)))
    refine sum_congr rfl fun z _ => ?_
    by_cases h : I ⊆ p z <;> simp [c, restrictMono,h]
  refine le_trans (dual_weight p hp (t+1) c ⟨x,mul_ne_zero hbx hwx⟩ hc) ?_
  apply card_le_card
  intro z hz
  have hz' := mem_supp.mp hz
  have hwz : w z ≠ 0 := fun h => hz' (by simp [c,h])
  apply lost_pivotal hu ⟨w,hw,hwz⟩
  exact fun h => hz' (by simp [c,hbnew z h])


/-- The submodule uses the very same evaluation map as the defect. -/
def evaluate (m r : ℕ) : Message m r →ₗ[Bit] (Point m → Bit) where
  toFun := eval
  map_add' a b := by
    funext x
    simp only [eval, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  map_smul' c a := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, eval, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp

def rm (m r : ℕ) : Code (Point m) := LinearMap.range (evaluate m r)

theorem mem_rm {w : Point m → Bit} :
    w ∈ rm m r ↔ ∃ a : Message m r, eval a = w := Iff.rfl

theorem rm_mul {w : Point m → Bit} (hw : w ∈ rm m r) (I : Point m) (hI : I.card ≤ t) :
    restrictMono id I w ∈ rm m (r+t) := by
  obtain ⟨a,rfl⟩ := mem_rm.mp hw
  let g : Index m r → Index m (r+t) := fun J =>
    ⟨J.val ∪ I, le_trans (card_union_le _ _) (Nat.add_le_add J.property hI)⟩
  let b : Message m (r+t) := fun K => ∑ J with g J = K, a J
  refine mem_rm.mpr ⟨b, ?_⟩
  funext x
  change (∑ K : Index m (r+t), if K.val ⊆ x then b K else 0) =
    if I ⊆ x then ∑ J : Index m r, if J.val ⊆ x then a J else 0 else 0
  rw [ite_sum_zero, ← sum_fiberwise univ g (fun J => if I ⊆ x then
      if J.val ⊆ x then a J else 0 else 0)]
  refine sum_congr rfl fun K _ => ?_
  unfold b
  rw [ite_sum_zero]
  refine sum_congr rfl fun J hJ => ?_
  rw [← (mem_filter.mp hJ).2]
  change (if J.val ∪ I ⊆ x then a J else 0) = _
  by_cases hx : I ⊆ x <;> simp [union_subset_iff, hx]

/-- Raised-code pivot bound specialized to the original Reed--Muller code.
    No interpolation, multiplication or distance hypothesis remains. -/
theorem rm_mark_pivots (r t : ℕ) (O : Finset (Point m)) (i : Point m) :
    (pivots (mark (rm m r) (rm m (r+t)) i) O).card = 0 ∨
    2 ^ (t+1) ≤ (pivots (mark (rm m r) (rm m (r+t)) i) O).card :=
  mark_pivots id Function.injective_id t (fun _ hw => rm_mul hw) O i

theorem defect_iff_active (r : ℕ) (O : Finset (Point m)) :
    0 < defect r O ↔ ∃ i, active (rm m r) O i := by
  rw [ambiguity]
  constructor
  · rintro ⟨a,ha,ho⟩
    obtain ⟨x, _,hx⟩ := coefficient_witness ha
    exact ⟨x,eval a,⟨mem_rm.mpr ⟨a,rfl⟩,ho⟩,hx⟩
  · rintro ⟨x,w,⟨hw,ho⟩,hx⟩
    obtain ⟨a,rfl⟩ := mem_rm.mp hw
    refine ⟨a,?_,ho⟩
    rintro rfl
    exact hx (by simp [eval])

theorem defect_mark (r t : ℕ) (O : Finset (Point m)) (hd : 0 < defect r O) :
    ∃ i, mark (rm m r) (rm m (r+t)) i O := by
  obtain ⟨i,hi⟩ := (defect_iff_active r O).mp hd
  exact ⟨i,active_mark hi⟩


private theorem sum_monomial (I : Point m) (hI : I.card < m) (c : Bit) :
    (∑ x : Point m, if I ⊆ x then c else 0) = 0 := by
  have hn : ¬ (univ : Point m) ⊆ I := by
    intro h
    have := card_le_card h
    simp at this
    omega
  obtain ⟨i,_,hi⟩ := not_subset.mp hn
  let f : Point m → Point m := fun x => if i ∈ x then x.erase i else insert i x
  have hsub : ∀ x, I ⊆ f x ↔ I ⊆ x := by
    intro x
    constructor
    · intro h j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      have := h hj
      by_cases hx : i ∈ x <;> simpa [f,hx,hji] using this
    · intro h j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      by_cases hx : i ∈ x <;> simp [f,hx,hji,h hj]
  refine sum_involution (fun x _ => f x) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro x _
    simp only [hsub]
    exact CharTwo.add_self_eq_zero _
  · intro x _ _ he
    have h : i ∈ f x ↔ i ∉ x := by
      by_cases hx : i ∈ x <;> simp [f,hx]
    rw [he] at h
    exact (iff_not_self h)
  · intro x _
    by_cases hx : i ∈ x <;> simp [f,hx,insert_erase]

theorem rm_total {w : Point m → Bit} (hw : w ∈ rm m r) (hr : r < m) :
    ∑ x, w x = 0 := by
  obtain ⟨a,rfl⟩ := mem_rm.mp hw
  unfold eval
  rw [sum_comm]
  exact sum_eq_zero fun I _ => sum_monomial _ (lt_of_le_of_lt I.property hr) _

theorem rm_moments {w : Point m → Bit} (hw : w ∈ rm m r) :
    moments id (m-r) w := by
  intro I hI
  exact rm_total (rm_mul hw I (le_refl _)) (by omega)

theorem rm_weight {w : Point m → Bit} (hw : w ∈ rm m r) (hw' : ∃ x, w x ≠ 0) :
    2 ^ (m-r) ≤ (supp w).card :=
  dual_weight id Function.injective_id (m-r) w hw' (rm_moments hw)

/-- A site pivotal for block failure yields a whole residual support of
    pivotal sites. This statement concerns the actual dimension defect. -/
theorem rm_block_pivots (r : ℕ) (O : Finset (Point m)) :
    (pivots (fun S => 0 < defect r S) O).card = 0 ∨
    2 ^ (m-r) ≤ (pivots (fun S => 0 < defect r S) O).card := by
  by_cases hn : (pivots (fun S => 0 < defect r S) O).card = 0
  · exact Or.inl hn
  right
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨_,hg,hg'⟩ := mem_pivots.mp hu
  obtain ⟨x, w, hw, hx⟩ := (defect_iff_active r O).mp hg
  refine le_trans (rm_weight hw.1 ⟨x,hx⟩) ?_
  apply card_le_card
  intro z hz
  have hwz := mem_supp.mp hz
  have hlost : ¬ active (rm m r) (insert u O) z :=
    fun h => hg' ((defect_iff_active r _).mpr ⟨z,h⟩)
  have he := (lost_iff ⟨w,hw,hwz⟩).mp hlost
  refine mem_pivots.mpr ⟨fun h => hwz (hw.2 z h),hg,?_⟩
  intro hf
  obtain ⟨j,hj⟩ := (defect_iff_active r _).mp hf
  exact hg' ((defect_iff_active r _).mpr ⟨j,(same_residual he j).mp hj⟩)


private def mono (I : Index m r) : Message m r := fun J => if J = I then 1 else 0

private theorem eval_mono (I : Index m r) (x : Point m) :
    eval (mono I) x = if I.val ⊆ x then 1 else 0 := by
  unfold eval
  rw [sum_eq_single_of_mem I (mem_univ _)]
  · simp [mono]
  · intro J _ h
    simp [mono,h]

/-- A monomial attains the lower bound. -/
theorem rm_weight_attained (h : r ≤ m) :
    ∃ a : Message m r, a ≠ 0 ∧ (supp (eval a)).card = 2 ^ (m-r) := by
  obtain ⟨I,_,hI⟩ := exists_subset_card_eq
    (show r ≤ (univ : Point m).card by simpa using h)
  let J : Index m r := ⟨I,hI.le⟩
  refine ⟨mono J,?_,?_⟩
  · intro he
    have := congrFun he J
    simp [mono] at this
  have hm : ∀ x, x ∈ supp (eval (mono J)) ↔ I ⊆ x := by
    intro x
    simp [eval_mono,J]
  have hc : (supp (eval (mono J))).card = ((univ \ I).powerset).card := by
    refine card_bij' (fun x _ => x \ I) (fun y _ => I ∪ y) ?_ ?_ ?_ ?_
    · intro x _
      exact mem_powerset.mpr (fun z hz => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩)
    · intro y _
      exact (hm _).mpr (subset_union_left)
    · intro x hx
      exact union_sdiff_of_subset ((hm _).mp hx)
    · intro y hy
      rw [union_sdiff_left]
      exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun _ hz =>
        (mem_sdiff.mp (mem_powerset.mp hy hz)).2)
  rw [hc, card_powerset, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hI]

private theorem linear_expansion (f : (E → Bit) →ₗ[Bit] Bit) (w : E → Bit) :
    f w = ∑ x, w x * f (Pi.single x 1) := by
  have he : w = ∑ x, w x • (Pi.single x 1 : E → Bit) := by
    funext y
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f w = f (∑ x, w x • (Pi.single x 1 : E → Bit)) := congrArg f he
    _ = _ := by simp [map_sum]

/-- Full simultaneous interpolation, on every set of size below the dual distance. -/
theorem interpolate (t : ℕ) (S : Finset (Point m)) (h : S.card < 2 ^ (t+1)) :
    Function.Surjective (test t S) := by
  intro y
  by_contra hn
  obtain ⟨f,hfy,hf⟩ := Submodule.exists_le_ker_of_notMem
    (show y ∉ LinearMap.range (test t S) from hn)
  let b : S → Bit := fun x => f (Pi.single x 1)
  have hb : ∃ x, b x ≠ 0 := by
    by_contra ht
    apply hfy
    rw [linear_expansion]
    apply sum_eq_zero
    intro x _
    have hz : b x = 0 := by
      by_contra h'
      exact ht ⟨x,h'⟩
    exact mul_eq_zero_of_right _ hz
  have hz : moments (fun x : S => x.val) (t+1) b := by
    intro I hI
    let J : Index m t := ⟨I,Nat.le_of_lt_succ hI⟩
    have he := LinearMap.mem_ker.mp (hf (LinearMap.mem_range_self (test t S) (mono J)))
    rw [linear_expansion] at he
    refine Eq.trans ?_ he
    refine sum_congr rfl fun x _ => ?_
    change (if I ⊆ x.val then b x else 0) = eval (mono J) x.val * b x
    rw [eval_mono]
    by_cases h' : I ⊆ x.val <;> simp [J,h']
  have hd := le_trans (dual_weight (fun x : S => x.val) Subtype.val_injective
    (t+1) b hb hz) (card_le_univ _)
  rw [Fintype.card_coe] at hd
  exact Nat.not_lt_of_le hd h


open Module

theorem k_dual (hr : r < m) : K m r + K m (m-1-r) = N m := by
  let S := (univ : Finset (Point m)).filter fun I => ¬ I.card ≤ r
  let T := (univ : Finset (Point m)).filter fun I => I.card ≤ m-1-r
  have he : T.card = S.card := by
    refine card_bij' (fun I _ => Iᶜ) (fun I _ => Iᶜ) ?_ ?_ ?_ ?_
    · intro I hI
      have := (mem_filter.mp hI).2
      simp only [S,mem_filter,mem_univ,true_and,card_compl,Fintype.card_fin]
      omega
    · intro I hI
      have := (mem_filter.mp hI).2
      simp only [T,mem_filter,mem_univ,true_and,card_compl,Fintype.card_fin]
      omega
    · intro I _
      exact compl_compl I
    · intro I _
      exact compl_compl I
  unfold K Index
  rw [Fintype.card_subtype,Fintype.card_subtype,he]
  exact (card_filter_add_card_filter_not _).trans ((card_univ).trans (card_point m))

theorem rm_dim (m r : ℕ) : finrank Bit (rm m r) = K m r := by
  have hinj : Function.Injective (evaluate m r) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro a ha
    by_contra hn
    obtain ⟨x, _,hx⟩ := coefficient_witness hn
    exact hx (congrFun ha x)
  rw [rm,LinearMap.finrank_range_of_inj hinj,finrank_pi]
  rfl

/-- Transpose of the full evaluation map. -/
def parity (m r : ℕ) : (Point m → Bit) →ₗ[Bit] Message m r where
  toFun b I := ∑ x, if I.val ⊆ x then b x else 0
  map_add' a b := by
    funext I
    simp only [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  map_smul' c a := by
    funext I
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp

theorem parity_surj (m r : ℕ) : Function.Surjective (parity m r) := by
  intro y
  by_contra hn
  obtain ⟨f,hfy,hf⟩ := Submodule.exists_le_ker_of_notMem
    (show y ∉ LinearMap.range (parity m r) from hn)
  let a : Message m r := fun I => f (Pi.single I 1)
  have ha : a ≠ 0 := by
    intro he
    apply hfy
    rw [linear_expansion]
    exact sum_eq_zero fun I _ => mul_eq_zero_of_right _ (congrFun he I)
  obtain ⟨x, _,hx⟩ := coefficient_witness ha
  have hz := LinearMap.mem_ker.mp (hf (LinearMap.mem_range_self (parity m r) (Pi.single x 1)))
  rw [linear_expansion] at hz
  apply hx
  refine Eq.trans ?_ hz
  unfold eval
  refine sum_congr rfl fun I _ => ?_
  have hi : parity m r (Pi.single x 1) I = if I.val ⊆ x then 1 else 0 := by
    change (∑ z, if I.val ⊆ z then (Pi.single x 1 : Point m → Bit) z else 0) = _
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp
    · intro z _ h
      simp [h]
  rw [hi]
  by_cases h : I.val ⊆ x <;> simp [h,a]

theorem parity_ker (hr : r < m) :
    LinearMap.ker (parity m r) = rm m (m-1-r) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro w hw
    rw [LinearMap.mem_ker]
    funext I
    exact rm_moments hw I.val (by have := I.property; omega)
  · have h := LinearMap.finrank_range_add_finrank_ker (parity m r)
    rw [LinearMap.range_eq_top.mpr (parity_surj m r),finrank_top,finrank_pi,
      finrank_pi,card_point] at h
    change K m r + _ = N m at h
    rw [rm_dim]
    exact Nat.add_left_cancel ((k_dual hr).trans h.symm)

/-- Duality for the nonfull orders. -/
theorem rm_dual (hr : r < m) (b : Point m → Bit) :
    checkWord (rm m r) b ↔ b ∈ rm m (m-1-r) := by
  constructor
  · intro hb
    rw [← parity_ker hr,LinearMap.mem_ker]
    funext I
    refine Eq.trans ?_ (hb (eval (mono I)) (mem_rm.mpr ⟨mono I,rfl⟩))
    change (∑ x, if I.val ⊆ x then b x else 0) = _
    refine sum_congr rfl fun x _ => ?_
    by_cases h : I.val ⊆ x <;> simp [eval_mono,h]
  · intro hb w hw
    obtain ⟨a,rfl⟩ := mem_rm.mp hw
    simp only [eval, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro I _
    have hz := rm_moments hb I.val (by have := I.property; omega)
    refine Eq.trans ?_ ((congrArg (fun z => z * a I) hz).trans (zero_mul _))
    simp only [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : I.val ⊆ x <;> simp [h]


end
end RM.Pivotal
