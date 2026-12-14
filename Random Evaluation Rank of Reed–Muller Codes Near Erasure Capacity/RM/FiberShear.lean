import RM.FiberAffine

/-!
For a binary matrix A, shear the cube by sending (v,y) to (v + Ay,y).
The transformation is involutive, has degree one in each coordinate,
and makes each pair of distinct points collide with probability at most
the reciprocal of the number of cells.
-/
namespace RM.FiberProduct
open Finset Pivotal
noncomputable section

/-- Under the uniform law this is a matrix of independent fair bits. -/
abbrev Mat (b d : ℕ) := Fin b → Fin d → Bit

variable {m b d : ℕ}

theorem bit_ext {x y : Point m} (h : ∀ i, bit i x = bit i y) : x = y := by
  ext i
  have he := h i
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [hx,hy,bit] at he ⊢

theorem bit_front (hb : b ≤ m) (x : Point m) (i : Fin b) :
    bit i (front hb x) = bit (Fin.castLE hb i) x := by
  simp [bit,front]

theorem bit_back (b : ℕ) (x : Point m) (i : Fin (m-b)) :
    bit i (back b x) = bit (offset b i) x := by
  simp [bit,back]

def shearLabel (hb : b ≤ m) (A : Mat b (m-b)) (u : Point m) : Point b :=
  univ.filter fun i => bit (Fin.castLE hb i) u +
    (∑ j, A i j * bit (offset b j) u) ≠ 0

def shear (hb : b ≤ m) (A : Mat b (m-b)) (u : Point m) : Point m :=
  join hb (shearLabel hb A u) (back b u)

theorem bit_label (hb : b ≤ m) (A : Mat b (m-b)) (u : Point m) (i : Fin b) :
    bit i (shearLabel hb A u) =
      bit (Fin.castLE hb i) u + ∑ j, A i j * bit (offset b j) u := by
  rw [bit,shearLabel]
  simp only [mem_filter,mem_univ,true_and]
  exact (show ∀ z : Bit, (if z ≠ 0 then 1 else 0) = z by decide) _

@[simp] theorem front_shear (hb : b ≤ m) (A : Mat b (m-b)) (u : Point m) :
    front hb (shear hb A u) = shearLabel hb A u := front_join _ _ _

@[simp] theorem back_shear (hb : b ≤ m) (A : Mat b (m-b)) (u : Point m) :
    back b (shear hb A u) = back b u := back_join _ _ _

theorem shear_bit_low (hb : b ≤ m) (A : Mat b (m-b)) (u : Point m) (i : Fin b) :
    bit (Fin.castLE hb i) (shear hb A u) =
      bit (Fin.castLE hb i) u + ∑ j, A i j * bit (offset b j) u := by
  rw [← bit_front,front_shear,bit_label]

theorem shear_bit_high (hb : b ≤ m) (A : Mat b (m-b)) (u : Point m) (i : Fin (m-b)) :
    bit (offset b i) (shear hb A u) = bit (offset b i) u := by
  rw [← bit_back,back_shear,bit_back]

theorem shear_affine (hb : b ≤ m) (A : Mat b (m-b)) : affine (shear hb A) := by
  intro i
  by_cases hi : i.val < b
  · let k : Fin b := ⟨i.val,hi⟩
    have he : i = Fin.castLE hb k := Fin.ext rfl
    have hm : (fun x => bit i (shear hb A x)) =
        bit i + ∑ j, A k j • bit (offset b j) := by
      funext u
      rw [he,shear_bit_low]
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [hm]
    exact (rm _ _).add_mem (bit_mem _) ((rm _ _).sum_mem fun _ _ =>
      (rm _ _).smul_mem _ (bit_mem _))
  · let j : Fin (m-b) := ⟨i.val-b,by omega⟩
    have he : offset b j = i := Fin.ext (Nat.add_sub_of_le (le_of_not_gt hi))
    have hm : (fun x => bit i (shear hb A x)) = bit i := by
      funext u
      rw [← he,shear_bit_high]
    rw [hm]
    exact bit_mem _

theorem shear_involutive (hb : b ≤ m) (A : Mat b (m-b)) :
    Function.Involutive (shear hb A) := by
  intro x
  have he : shearLabel hb A (shear hb A x) = front hb x := by
    apply bit_ext
    intro i
    rw [bit_label,shear_bit_low,bit_front]
    simp only [shear_bit_high]
    exact (show ∀ a b : Bit, a + b + b = a by decide) _ _
  change join hb (shearLabel hb A (shear hb A x)) (back b (shear hb A x)) = x
  rw [he,back_shear,join_proj]

/-- Mask in the coordinates of one graph y ↦ (v+Ay,y). -/
def graphCell (hb : b ≤ m) (A : Mat b (m-b)) (O : Finset (Point m)) (v : Point b) :=
  cell hb (O.image (shear hb A)) v

theorem graphCell_iff (hb : b ≤ m) (A : Mat b (m-b)) (O : Finset (Point m))
    (v : Point b) (y : Point (m-b)) :
    y ∈ graphCell hb A O v ↔ shear hb A (join hb v y) ∈ O := by
  simp only [graphCell,cell,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    rwa [← he,shear_involutive hb A x]
  · exact fun h => mem_image.mpr ⟨_,h,shear_involutive hb A _⟩

theorem graphCell_triangular (hb : b ≤ m) (A : Mat b (m-b)) (j : ℤ)
    (O : Finset (Point m)) :
    ∑ v : Point b, testRank (m-b) (j-v.card) (graphCell hb A O v) ≤ testRank m j O :=
  triangular_image hb j (shear_affine hb A) O

/-- Change one column of the random matrix by the indicator of X. -/
def toggle (k : Fin d) (X : Point b) (A : Mat b d) : Mat b d :=
  fun i j => A i j + if j = k then bit i X else 0

theorem toggle_twice (k : Fin d) (X : Point b) (A : Mat b d) :
    toggle k X (toggle k X A) = A := by
  funext i j
  exact (show ∀ a b : Bit, a + b + b = a by decide) _ _

theorem label_toggle (hb : b ≤ m) (k : Fin (m-b)) (X : Point b)
    (A : Mat b (m-b)) (u : Point m) (i : Fin b) :
    bit i (shearLabel hb (toggle k X A) u) =
      bit i (shearLabel hb A u) + bit i X * bit (offset b k) u := by
  rw [bit_label,bit_label]
  simp only [toggle,add_mul,sum_add_distrib,add_assoc]
  have he : (∑ j : Fin (m-b), (if j = k then bit i X else 0) * bit (offset b j) u) =
      bit i X * bit (offset b k) u := by
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · simp
    · intro j _ hj
      simp [hj]
  rw [he]

def collisions (hb : b ≤ m) (u v : Point m) : Finset (Mat b (m-b)) :=
  univ.filter fun A => shearLabel hb A u = shearLabel hb A v

theorem collision_label (hb : b ≤ m) {u v : Point m} {k : Fin (m-b)}
    (hk : bit (offset b k) u ≠ bit (offset b k) v)
    {A : Mat b (m-b)} (ha : A ∈ collisions hb u v) (X : Point b) (i : Fin b) :
    bit i (shearLabel hb (toggle k X A) u) + bit i (shearLabel hb (toggle k X A) v) =
      bit i X := by
  rw [label_toggle,label_toggle,(mem_filter.mp ha).2]
  exact (show ∀ a x y z : Bit, y ≠ z → (a+x*y) + (a+x*z) = x by decide) _ _ _ _ hk

theorem collision_card (hb : b ≤ m) (u v : Point m) (huv : u ≠ v) :
    (collisions hb u v).card * N b ≤ Fintype.card (Mat b (m-b)) := by
  by_cases h : back b u = back b v
  · have he : collisions hb u v = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A ha
      apply huv
      apply (shear_involutive hb A).injective
      rw [shear,shear,(mem_filter.mp ha).2,h]
    simp [he]
  have hk : ∃ k : Fin (m-b), bit (offset b k) u ≠ bit (offset b k) v := by
    by_contra hn
    apply h
    apply bit_ext
    intro k
    rw [bit_back,bit_back]
    exact by_contra fun hh => hn ⟨k,hh⟩
  obtain ⟨k,hk⟩ := hk
  let S := (collisions hb u v) ×ˢ (univ : Finset (Point b))
  let f := fun z : Mat b (m-b) × Point b => toggle k z.2 z.1
  have hf : Set.InjOn f (↑S : Set (Mat b (m-b) × Point b)) := by
    rintro ⟨A,X⟩ hA ⟨B,Y⟩ hB hAB
    change toggle k X A = toggle k Y B at hAB
    have hX : X = Y := by
      apply bit_ext
      intro i
      rw [← collision_label hb hk (mem_product.mp hA).1 X i,
          ← collision_label hb hk (mem_product.mp hB).1 Y i,hAB]
    subst Y
    have hm := congrArg (toggle k X) hAB
    rw [toggle_twice,toggle_twice] at hm
    rw [hm]
  have hc := card_le_univ (S.image f)
  rw [card_image_of_injOn hf,card_product,card_univ,card_point] at hc
  exact hc

/-- Collision probability for a uniform random shear. -/
theorem collision_prob (hb : b ≤ m) (u v : Point m) (huv : u ≠ v) :
    ((collisions hb u v).card : ℝ) / Fintype.card (Mat b (m-b)) ≤ 1 / (N b : ℝ) := by
  have hm : 0 < (Fintype.card (Mat b (m-b)) : ℝ) := by positivity
  rw [div_le_div_iff₀ hm (N_pos_cast _),one_mul]
  exact_mod_cast collision_card hb u v huv

end
end RM.FiberProduct
