import RM.Pivotal

/-!
Product coordinates on the binary cube and multilinear expansion along
the free variables. These statements hold for arbitrary dimensions and
do not involve the parameters of a deletion plan.
-/
namespace RM.FiberProduct
open Finset Pivotal
noncomputable section

variable {m b r : ℕ}

/-- The final m-b coordinate positions, in their original order. -/
def offset (b : ℕ) (k : Fin (m-b)) : Fin m := ⟨b + k.val,by omega⟩

theorem offset_injective (b : ℕ) :
    Function.Injective (offset (m:=m) b) := by
  intro i j h
  have he : b + i.val = b + j.val := congrArg Fin.val h
  exact Fin.ext (Nat.add_left_cancel he)

def front (hb : b ≤ m) (x : Point m) : Point b :=
  univ.filter (fun k => Fin.castLE hb k ∈ x)

def back (b : ℕ) (x : Point m) : Point (m-b) :=
  univ.filter (fun k => offset b k ∈ x)

def join (hb : b ≤ m) (x : Point b) (y : Point (m-b)) : Point m :=
  x.image (Fin.castLE hb) ∪ y.image (offset b)

theorem separate (hb : b ≤ m) (i : Fin b) (j : Fin (m-b)) :
    Fin.castLE hb i ≠ offset b j := by
  intro h
  have he : i.val = b + j.val := congrArg Fin.val h
  omega

@[simp] theorem front_join (hb : b ≤ m) (x : Point b) (y : Point (m-b)) :
    front hb (join hb x y) = x := by
  ext i
  simp only [front,mem_filter,mem_univ,true_and,join,mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨j,hj,hij⟩ := mem_image.mp h
      rwa [← Fin.castLE_injective hb hij]
    · obtain ⟨j,_,hj⟩ := mem_image.mp h
      exact False.elim (separate hb i j hj.symm)
  · exact fun h => Or.inl (mem_image_of_mem _ h)

@[simp] theorem back_join (hb : b ≤ m) (x : Point b) (y : Point (m-b)) :
    back b (join hb x y) = y := by
  ext i
  simp only [back,mem_filter,mem_univ,true_and,join,mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨j,_,hj⟩ := mem_image.mp h
      exact False.elim (separate hb j i hj)
    · obtain ⟨j,hj,hij⟩ := mem_image.mp h
      rwa [← offset_injective b hij]
  · exact fun h => Or.inr (mem_image_of_mem _ h)

@[simp] theorem join_proj (hb : b ≤ m) (x : Point m) :
    join hb (front hb x) (back b x) = x := by
  ext i
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
  · intro h
    by_cases hi : i.val < b
    · let j : Fin b := ⟨i.val,hi⟩
      have he : Fin.castLE hb j = i := Fin.ext rfl
      exact mem_union_left _ (mem_image.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,he.symm ▸ h⟩,he⟩)
    · let j : Fin (m-b) := ⟨i.val-b,by omega⟩
      have he : offset b j = i := Fin.ext (Nat.add_sub_of_le (le_of_not_gt hi))
      exact mem_union_right _ (mem_image.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,he.symm ▸ h⟩,he⟩)

theorem join_card (hb : b ≤ m) (x : Point b) (y : Point (m-b)) :
    (join hb x y).card = x.card + y.card := by
  have hd : Disjoint (x.image (Fin.castLE hb)) (y.image (offset b)) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    obtain ⟨k,_,hk⟩ := mem_image.mp hi'
    exact separate hb j k hk.symm
  rw [join,card_union_of_disjoint hd,card_image_of_injective _ (Fin.castLE_injective hb),
    card_image_of_injective _ (offset_injective b)]

theorem join_subset (hb : b ≤ m) (I x : Point b) (J y : Point (m-b)) :
    join hb I J ⊆ join hb x y ↔ I ⊆ x ∧ J ⊆ y := by
  constructor
  · intro h
    have h₁ : front hb (join hb I J) ⊆ front hb (join hb x y) :=
      fun _ hu => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hu).2⟩
    have h₂ : back b (join hb I J) ⊆ back b (join hb x y) :=
      fun _ hu => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hu).2⟩
    simpa only [front_join,back_join] using And.intro h₁ h₂
  · rintro ⟨hI,hJ⟩
    exact union_subset_union (image_mono _ hI) (image_mono _ hJ)

def pairEquiv (hb : b ≤ m) : Point (m-b) × Point b ≃ Point m :=
  ⟨fun p => join hb p.2 p.1,fun u => (back b u,front hb u),
    fun _ => Prod.ext (back_join _ _ _) (front_join _ _ _),join_proj hb⟩

theorem join_injective (hb : b ≤ m) (x : Point b) : Function.Injective (join hb x) :=
  Function.LeftInverse.injective (g := back b) (back_join hb x)

/-- Untruncated coefficient array, interpreted as a multilinear polynomial. -/
def zeta (c : Point m → Bit) (x : Point m) : Bit :=
  ∑ I : Point m, if I ⊆ x then c I else 0

def degreeLE (r : ℕ) (c : Point m → Bit) : Prop :=
  ∀ I, r < I.card → c I = 0

theorem zeta_zero {c : Point m → Bit} (h : ∀ x, zeta c x = 0) : ∀ I, c I = 0 := by
  intro I
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have he := h I
    rw [zeta,sum_eq_single_of_mem I (mem_univ _),if_pos (Subset.refl _)] at he
    · exact he
    · intro J _ hn
      split
      next hs => exact ih J ⟨hs,fun h => hn (Subset.antisymm hs h)⟩
      next => rfl

theorem zeta_eval (c : Point m → Bit) (hc : degreeLE r c) (x : Point m) :
    zeta c x = eval (m:=m) (r:=r) (fun I => c I.val) x := by
  let f := fun I : Point m => if I ⊆ x then c I else 0
  have he := Fintype.sum_subtype_add_sum_subtype (fun I : Point m => I.card ≤ r) f
  have hz : (∑ I : {I : Point m // ¬ I.card ≤ r}, f I.val) = 0 := by
    refine sum_eq_zero fun I _ => ?_
    simp [f,hc _ (lt_of_not_ge I.property)]
  rw [hz,add_zero] at he
  exact he.symm

theorem mem_iff {w : Point m → Bit} :
    w ∈ rm m r ↔ ∃ c : Point m → Bit, degreeLE r c ∧ zeta c = w := by
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := mem_rm.mp h
    let c : Point m → Bit := fun I => if hi : I.card ≤ r then a ⟨I,hi⟩ else 0
    have hc : degreeLE r c := by
      intro I hi
      simp only [c,dif_neg (not_le_of_gt hi)]
    refine ⟨c,hc,?_⟩
    funext x
    rw [zeta_eval c hc]
    have ha : (fun I : Index m r => c I.val) = a := by
      funext I
      simp only [c,dif_pos I.property]
    rw [ha]
  · rintro ⟨c,hc,rfl⟩
    exact mem_rm.mpr ⟨_,(funext (zeta_eval c hc)).symm⟩

theorem raise {w : Point m → Bit} (h : w ∈ rm m r) {s : ℕ} (hrs : r ≤ s) :
    w ∈ rm m s := by
  obtain ⟨c,hc,rfl⟩ := mem_iff.mp h
  exact mem_iff.mpr ⟨c,fun I hi => hc I (hrs.trans_lt hi),rfl⟩

theorem zeta_join (hb : b ≤ m) (c : Point m → Bit) (x : Point b) (y : Point (m-b)) :
    zeta c (join hb x y) = zeta (fun J => zeta (fun I => c (join hb I J)) x) y := by
  unfold zeta
  rw [← Equiv.sum_comp (pairEquiv hb), Fintype.sum_prod_type]
  refine sum_congr rfl fun J _ => ?_
  change (∑ I : Point b, if join hb I J ⊆ join hb x y then c (join hb I J) else 0) = _
  by_cases hJ : J ⊆ y
  · simp only [join_subset,hJ,and_true,if_true]
  · simp [join_subset,hJ]

/-- At each free-variable monomial J the label polynomial has degree
at most r-|J|. A negative allowance forces its coefficient to vanish. -/
def admissible (r : ℕ) (h : Point (m-b) → Point b → Bit) : Prop :=
  ∀ J, h J ∈ rm b (r-J.card) ∧ (r < J.card → h J = 0)

theorem expand (hb : b ≤ m) {w : Point m → Bit} (hw : w ∈ rm m r) :
    ∃ h : Point (m-b) → Point b → Bit, admissible (m:=m) (b:=b) r h ∧
      ∀ x y, w (join hb x y) = zeta (fun J => h J x) y := by
  obtain ⟨c,hc,rfl⟩ := mem_iff.mp hw
  refine ⟨fun J => zeta (fun I => c (join hb I J)),?_,zeta_join hb c⟩
  intro J
  constructor
  · refine mem_iff.mpr ⟨_,?_,rfl⟩
    intro I hI
    apply hc
    rw [join_card]
    omega
  · intro hJ
    funext x
    have hz (I : Point b) : c (join hb I J) = 0 := hc _ (by rw [join_card]; omega)
    simp [zeta,hz]

/-- Arbitrary admissible label coefficients can be assembled independently. -/
theorem assemble (hb : b ≤ m) (h : Point (m-b) → Point b → Bit)
    (hh : admissible (m:=m) (b:=b) r h) :
    ∃ w ∈ rm m r, ∀ x y, w (join hb x y) = zeta (fun J => h J x) y := by
  have hh' (J : Point (m-b)) := mem_iff.mp (hh J).1
  let c := fun J => Classical.choose (hh' J)
  have hc (J : Point (m-b)) : degreeLE (r-J.card) (c J) ∧ zeta (c J) = h J :=
    Classical.choose_spec (hh' J)
  let a := fun u : Point m => c (back b u) (front hb u)
  have ha : degreeLE r a := by
    intro u hu
    have hu' : r < (front hb u).card + (back b u).card := by
      rwa [← join_card hb,join_proj]
    by_cases hj : r < (back b u).card
    · have hz := (hc (back b u)).2.trans ((hh _).2 hj)
      exact zeta_zero (fun x => congrFun hz x) _
    · exact (hc (back b u)).1 _ (by omega)
  refine ⟨zeta a,mem_iff.mpr ⟨a,ha,rfl⟩,?_⟩
  intro x y
  rw [zeta_join]
  have he (J : Point (m-b)) : zeta (fun I => a (join hb I J)) = h J := by
    simpa only [a,back_join,front_join] using (hc J).2
  simp only [he]

/-- Every label function occurs at full label degree. -/
theorem full_label (g : Point b → Bit) : g ∈ rm b b := by
  have he : K b b = N b := by
    unfold K Index
    rw [Fintype.card_subtype]
    have hc (I : Point b) : I.card ≤ b := by
      simpa only [Fintype.card_fin] using card_le_univ I
    rw [filter_true_of_mem (fun I _ => hc I),card_univ,card_point]
  have hh : rm b b = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [rm_dim,Module.finrank_pi,card_point,he]
  rw [hh]
  exact Submodule.mem_top

/-- A minimal label degree on a set of allowed labels. -/
def witness (P : Point b → Prop) (x : Point b) (t : ℕ) : Prop :=
  ∃ g ∈ rm b t, g x ≠ 0 ∧ ∀ z, g z ≠ 0 → P z

theorem witness_exists (P : Point b → Prop) (x : Point b) (hx : P x) :
    witness P x b := by
  let g := fun z : Point b => if z = x then (1:Bit) else 0
  refine ⟨g,full_label g,by simp [g],?_⟩
  intro z hz
  by_cases h : z = x
  · exact h.symm ▸ hx
  · exact False.elim (hz (if_neg h))

def first (P : Point b → Prop) (x : Point b) (t : ℕ) : Prop :=
  witness P x t ∧ ∀ j < t, ¬witness P x j

theorem first_exists (P : Point b → Prop) (x : Point b) (hx : P x) :
    ∃ t, first P x t ∧ t ≤ b := by
  classical
  have h : ∃ t, witness P x t := ⟨b,witness_exists _ _ hx⟩
  exact ⟨Nat.find h,⟨Nat.find_spec h,fun _ hj => Nat.find_min h hj⟩,
    Nat.find_min' h (witness_exists _ _ hx)⟩

/-- The restriction to x after imposing zero on all labels outside P. -/
def slice (hb : b ≤ m) (P : Point b → Prop) (x : Point b) (r : ℕ)
    (u : Point (m-b) → Bit) : Prop :=
  ∃ w ∈ rm m r, (∀ z, ¬P (front hb z) → w z = 0) ∧ ∀ y, w (join hb x y) = u y

variable {P : Point b → Prop} {x : Point b} {t : ℕ}

theorem slice_coeff (hb : b ≤ m) (ht : first P x t) (u : Point (m-b) → Bit) :
    slice hb P x r u ↔ ∃ c : Point (m-b) → Bit,
      (∀ J, r < t + J.card → c J = 0) ∧ zeta c = u := by
  constructor
  · rintro ⟨w,hw,hP,hu⟩
    obtain ⟨h,hh,he⟩ := expand hb hw
    refine ⟨fun J => h J x,?_,funext fun y => (he x y).symm.trans (hu y)⟩
    intro J hj
    by_cases hJ : r < J.card
    · exact congrFun ((hh J).2 hJ) x
    by_contra hn
    refine ht.2 (r-J.card) (by omega) ⟨h J,(hh J).1,hn,?_⟩
    intro z hz
    by_contra hzp
    apply hz
    refine zeta_zero (c:=fun I => h I z) ?_ J
    intro y
    rw [← he]
    apply hP
    rwa [front_join]
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨g,hg,hx,hP⟩ := ht.1
    let h := fun J : Point (m-b) => (c J / g x) • g
    have hh : admissible (m:=m) (b:=b) r h := by
      intro J
      by_cases hj : r < t + J.card
      · have hz : h J = 0 := by simp [h,hc _ hj]
        exact ⟨hz.symm ▸ (rm _ _).zero_mem,fun _ => hz⟩
      · exact ⟨(rm _ _).smul_mem _ (raise hg (by omega)),fun hn => False.elim (hj (by omega))⟩
    obtain ⟨w,hw,he⟩ := assemble hb h hh
    refine ⟨w,hw,?_,?_⟩
    · intro z hz
      have hg0 : g (front hb z) = 0 := by_contra fun hn => hz (hP _ hn)
      have h' := he (front hb z) (back b z)
      rw [join_proj] at h'
      rw [h']
      simp [zeta,h,hg0]
    · intro y
      rw [he]
      have h' : (fun J => h J x) = c := by
        funext J
        exact div_mul_cancel₀ _ hx
      rw [h']

theorem slice_low (hb : b ≤ m) (ht : first P x t) (hrt : r < t)
    (u : Point (m-b) → Bit) : slice hb P x r u ↔ u = 0 := by
  rw [slice_coeff hb ht]
  constructor
  · rintro ⟨c,hc,rfl⟩
    have he (J : Point (m-b)) : c J = 0 := hc J (by omega)
    funext y
    simp [zeta,he]
  · rintro rfl
    exact ⟨0,fun _ _ => rfl,by funext y; simp [zeta]⟩

theorem slice_high (hb : b ≤ m) (ht : first P x t) (hrt : t ≤ r)
    (u : Point (m-b) → Bit) : slice hb P x r u ↔ u ∈ rm (m-b) (r-t) := by
  rw [slice_coeff hb ht,mem_iff]
  apply exists_congr
  intro c
  apply and_congr_left
  intro _
  unfold degreeLE
  apply forall_congr'
  intro J
  exact imp_congr (by omega) Iff.rfl

end
end RM.FiberProduct
