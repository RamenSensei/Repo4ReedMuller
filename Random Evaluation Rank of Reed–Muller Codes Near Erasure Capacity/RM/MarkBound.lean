import RM.Pivotal
import RM.Events
import RM.Support

/-!
A finite difference proof of the single-site bound. All sums use the original
product measure. We intersect marks with one information set of the raised
dual and use transitivity before summing over the coordinates.
-/

namespace RM.Pivotal
open Finset Module
open scoped symmDiff
noncomputable section

variable {m r t : ℕ}

private theorem rm_raise {w : Point m → Bit} (hw : w ∈ rm m r) (ht : r ≤ t) :
    w ∈ rm m t := by
  have hh := rm_mul hw ∅ (show (∅ : Point m).card ≤ t-r by simp)
  have he : restrictMono id ∅ w = w := by funext x; simp [restrictMono]
  rw [he,Nat.add_sub_of_le ht] at hh
  exact hh

private theorem shifted_mono (I z : Point m) :
    (fun x : Point m => if I ⊆ x ∆ z then (1 : Bit) else 0) ∈ rm m I.card := by
  induction I using Finset.induction_on with
  | empty =>
    let a : Message m 0 := fun _ => 1
    have h : eval a = fun _ => (1 : Bit) := by
      funext x
      unfold eval
      let J : Index m 0 := ⟨∅,by simp⟩
      rw [sum_eq_single_of_mem J (mem_univ _)]
      · simp [J,a]
      · intro K _ hn
        exact False.elim (hn (Subtype.ext (card_eq_zero.mp (Nat.eq_zero_of_le_zero K.property))))
    simp only [card_empty, empty_subset, ↓reduceIte]
    exact mem_rm.mpr ⟨a,h⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi]
    let w : Point m → Bit := fun x => if I ⊆ x ∆ z then 1 else 0
    have hw : w ∈ rm m I.card := ih
    have hh := rm_mul hw {i} (show ({i} : Point m).card ≤ 1 by simp)
    by_cases hz : i ∈ z
    · have he : (fun x : Point m => if insert i I ⊆ x ∆ z then (1 : Bit) else 0) =
          w - restrictMono id {i} w := by
        funext x
        by_cases hx : i ∈ x <;> simp [w,restrictMono,insert_subset_iff,mem_symmDiff,hz,hx]
      rw [he]
      exact (rm _ _).sub_mem (rm_raise hw (Nat.le_succ _)) hh
    · have he : (fun x : Point m => if insert i I ⊆ x ∆ z then (1 : Bit) else 0) =
          restrictMono id {i} w := by
        funext x
        by_cases hx : i ∈ x <;> simp [w,restrictMono,insert_subset_iff,mem_symmDiff,hz,hx]
      rw [he]
      exact hh

theorem rm_shift {w : Point m → Bit} (hw : w ∈ rm m r) (z : Point m) :
    (fun x : Point m => w (x ∆ z)) ∈ rm m r := by
  obtain ⟨a,rfl⟩ := mem_rm.mp hw
  have he : (fun x : Point m => eval a (x ∆ z)) =
      ∑ I : Index m r, a I • (fun x : Point m => if I.val ⊆ x ∆ z then (1 : Bit) else 0) := by
    funext x
    simp [Finset.sum_apply, eval]
  rw [he]
  exact (rm _ _).sum_mem fun I _ =>
    (rm _ _).smul_mem _ (rm_raise (shifted_mono _ _) I.property)


private def shiftSet (z : Point m) (O : Finset (Point m)) :=
  O.image (fun x => x ∆ z)

private theorem shiftSet_twice (z : Point m) (O : Finset (Point m)) :
    shiftSet z (shiftSet z O) = O := by
  simp [shiftSet, image_image,Function.comp_def,symmDiff_symmDiff_cancel_right]

private theorem shiftSet_card (z : Point m) (O : Finset (Point m)) :
    (shiftSet z O).card = O.card := by
  have he : Function.Involutive (fun x : Point m => x ∆ z) :=
    fun x => symmDiff_symmDiff_cancel_right _ _
  exact card_image_of_injective _ he.injective

private theorem shift_active {O : Finset (Point m)} {i : Point m} (z : Point m)
    (hi : active (rm m r) O i) : active (rm m r) (shiftSet z O) (i ∆ z) := by
  obtain ⟨w,⟨hw,ho⟩,hi⟩ := hi
  refine ⟨_,⟨rm_shift hw z, ?_⟩,?_⟩
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    simpa [symmDiff_symmDiff_cancel_right] using ho x hx
  · simpa [symmDiff_symmDiff_cancel_right] using hi

private theorem shift_mark {O : Finset (Point m)} {i : Point m} (z : Point m)
    (h : r+t < m) (hi : mark (rm m r) (rm m (r+t)) i O) :
    mark (rm m r) (rm m (r+t)) (i ∆ z) (shiftSet z O) := by
  intro b hb hv
  have hb' := (rm_dual h _).mpr (rm_shift ((rm_dual h _).mp hb) z)
  exact hi _ hb' (fun x hx => hv _ (shift_active z hx))

theorem mark_transitive (h : r+t < m) (p : ℝ) (i j : Point m) :
    iid p (indicatorOf (mark (rm m r) (rm m (r+t)) i)) =
    iid p (indicatorOf (mark (rm m r) (rm m (r+t)) j)) := by
  let z := i ∆ j
  unfold iid
  refine sum_bij' (fun O _ => shiftSet z O) (fun O _ => shiftSet z O)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun O _ => shiftSet_twice z O) (fun O _ => shiftSet_twice z O) ?_
  intro O _
  have he : mark (rm m r) (rm m (r+t)) i O ↔
      mark (rm m r) (rm m (r+t)) j (shiftSet z O) := by
    constructor
    · intro hi
      have hh := shift_mark z h hi
      rwa [show i ∆ z = j by exact symmDiff_symmDiff_cancel_left _ _] at hh
    · intro hj
      have hh := shift_mark z h hj
      rwa [shiftSet_twice,show j ∆ z = i by
        unfold z
        rw [symmDiff_comm i j, symmDiff_symmDiff_cancel_left]] at hh
  by_cases h' : mark (rm m r) (rm m (r+t)) i O
  · simp [mass,shiftSet_card,indicatorOf,h',he.mp h']
  · simp [mass,shiftSet_card,indicatorOf,h',mt he.mpr h']


private def low (m d : ℕ) := (univ : Finset (Point m)).filter fun x => x.card ≤ d

private theorem low_card (m d : ℕ) : (low m d).card = K m d := by
  unfold K Index low
  rw [Fintype.card_subtype]

private theorem low_surj {d : ℕ} (S : Finset (Point m)) (h : S ⊆ low m d) :
    Function.Surjective (test d S) := by
  have hi : Function.Injective (test d (low m d)) :=
    (defect_zero_iff _ _).mp (interpolates d _ fun x hx => mem_filter.mpr ⟨mem_univ _,hx⟩)
  have he : finrank Bit (Message m d) = finrank Bit (↥(low m d) → Bit) := by
    rw [finrank_pi,finrank_pi,Fintype.card_coe,low_card]; rfl
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  intro y
  let f : ↥(low m d) → Bit := fun x => if hx : x.val ∈ S then y ⟨x.val,hx⟩ else 0
  obtain ⟨a,ha⟩ := hs f
  refine ⟨a, ?_⟩
  funext x
  have hh := congrFun ha ⟨x.val,h x.property⟩
  simpa [test,f,x.property] using hh

def live (H : Code (Point m)) (O : Finset (Point m)) : Finset (Point m) := by
  classical
  exact univ.filter (fun x => active H O x)

@[simp] theorem mem_live {H : Code (Point m)} {O : Finset (Point m)} {x : Point m} :
    x ∈ live H O ↔ active H O x := by
  classical
  simp [live]


/-- Every check determined on the live coordinates is determined on every
    marked coordinate. The intersection with the low-weight information
    set therefore has size at most the size of the residual support. -/
theorem low_mark_count (h : r+t < m) (O : Finset (Point m)) :
    ∑ i ∈ low m (m-1-(r+t)), indicatorOf (mark (rm m r) (rm m (r+t)) i) O ≤
      ((live (rm m r) O).card : ℝ) := by
  classical
  let d := m-1-(r+t)
  let V := live (rm m r) O
  let S := (low m d).filter (fun i => mark (rm m r) (rm m (r+t)) i O)
  have hk : LinearMap.ker (test d V) ≤ LinearMap.ker (test d S) := by
    intro a ha
    apply mem_test_ker.mpr
    intro i hi
    have hc : checkWord (rm m (r+t)) (eval a) := (rm_dual h _).mpr (mem_rm.mpr ⟨a,rfl⟩)
    exact (mem_filter.mp hi).2 _ hc (fun z hz => mem_test_ker.mp ha z (mem_live.mpr hz))
  have hd : defect d V ≤ defect d S := Submodule.finrank_mono hk
  have hs : obsRank d S = S.card := by
    rw [obsRank,LinearMap.range_eq_top.mpr (low_surj S (filter_subset _ _)),
      finrank_top,finrank_pi,Fintype.card_coe]
  have h₁ := rank_nullity d V
  have h₂ := rank_nullity d S
  have h₃ := rank_le_size d V
  have hcard : S.card ≤ V.card := by omega
  have he : ∑ i ∈ low m d, indicatorOf (mark (rm m r) (rm m (r+t)) i) O =
      (S.card : ℝ) := by
    unfold indicatorOf
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [he]
  exact_mod_cast hcard


theorem mark_vs_active (h : r+t < m) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Point m) :
    (K m (m-1-(r+t)) : ℝ) * iid p (indicatorOf (mark (rm m r) (rm m (r+t)) i)) ≤
    ∑ j, iid p (indicatorOf (fun O => active (rm m r) O j)) := by
  classical
  let d := m-1-(r+t)
  let g := fun j => indicatorOf (mark (rm m r) (rm m (r+t)) j)
  have he : (K m d : ℝ) * iid p (g i) = ∑ j ∈ low m d, iid p (g j) := by
    calc
      _ = ∑ _j ∈ low m d, iid p (g i) := by
        rw [sum_const,nsmul_eq_mul,low_card]
      _ = _ := sum_congr rfl fun j _ => mark_transitive h p i j
  rw [he]
  unfold iid
  rw [sum_comm, sum_comm (s := (univ : Finset (Point m)))]
  refine sum_le_sum fun O _ => ?_
  rw [← mul_sum, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp hp' O)
  refine (low_mark_count h O).trans ?_
  unfold indicatorOf
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact le_rfl

/-- Single-site estimate in product measure. The factor 1-p remains
    on the right, including for rates near one. -/
theorem mark_bound (h : r+t < m) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1)
    (i : Point m) :
    ((p-q) * (K m (m-1-(r+t)) : ℝ)) * iid p (indicatorOf (mark (rm m r) (rm m (r+t)) i)) ≤
      (1-p) * iid q (mean m r) := by
  rw [mul_assoc]
  have ha := mark_vs_active h (hq.trans hqp) hp i
  have hd := support_difference m r hq hqp hp
  have hn : 0 ≤ iid p (mean m r) :=
    sum_nonneg fun O _ => mul_nonneg (mass_nonneg (hq.trans hqp) hp O) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hqp)).trans
    (hd.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hn) (sub_nonneg.mpr hp)))

theorem mark_bound_rate (h : r+t < m) {v : ℝ} (hv : 0 ≤ v) (hp : rate m r + v ≤ 1)
    (i : Point m) :
    (v * (K m (m-1-(r+t)) : ℝ)) *
      iid (rate m r + v) (indicatorOf (mark (rm m r) (rm m (r+t)) i)) ≤
      (1 - (rate m r + v)) * iid (rate m r) (mean m r) := by
  have hh := mark_bound h (rate_mem m r).1 (le_add_of_nonneg_right hv) hp i
  rwa [add_sub_cancel_left] at hh

end
end RM.Pivotal

