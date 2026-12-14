import RM.CutInvariant

/-!
Dimension of the shortened and punctured image on a union of small
fibers. The low-order label coefficients live in a single shortened
label code. Higher-order coefficients only require their values on
the selected labels.
-/
namespace RM.Cut
open Finset History FiberProduct Pivotal
noncomputable section

variable {m b r j : ℕ}

theorem dim_cover {X V : Type} [AddCommGroup X] [Module Bit X] [Module.Finite Bit X]
    [AddCommGroup V] [Module Bit V] [Module.Finite Bit V] {Y : Type} (e : V → Y)
    (he : Function.Injective e) (g : X → Y) (hg : ∀ v, ∃ x, g x = e v) :
    Module.finrank Bit V ≤ Module.finrank Bit X := by
  let f := fun v => Classical.choose (hg v)
  have hf (v : V) : g (f v) = e v := Classical.choose_spec (hg v)
  have hinj : Function.Injective f := by
    intro u v h
    apply he
    rw [← hf u,← hf v,h]
  let a := (Module.finBasis Bit V).equivFun.toEquiv
  let b := (Module.finBasis Bit X).equivFun.toEquiv
  have hc := Fintype.card_le_of_injective (b ∘ f ∘ a.symm)
    (b.injective.comp (hinj.comp a.symm.injective))
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
  unfold Bit at hc
  rw [ZMod.card] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

/-- The union of the complete fibers indexed by Z. -/
def cylinder (hb : b ≤ m) (Z : Finset (Point b)) :=
  univ.filter fun z => front hb z ∈ Z

@[simp] theorem mem_cylinder (hb : b ≤ m) (Z : Finset (Point b)) (z : Point m) :
    z ∈ cylinder hb Z ↔ front hb z ∈ Z := by
  simp [cylinder]

theorem cylinder_card (hb : b ≤ m) (Z : Finset (Point b)) :
    (cylinder hb Z).card = Z.card * N (m-b) := by
  have he : (cylinder hb Z).card = (Z ×ˢ (univ : Finset (Point (m-b)))).card := by
    refine card_bij' (fun z _ => (front hb z,back b z)) (fun p _ => join hb p.1 p.2)
      (fun z hz => mem_product.mpr ⟨(mem_cylinder _ _ _).mp hz,mem_univ _⟩) ?_
      (fun _ _ => join_proj _ _) (fun _ _ => Prod.ext (front_join _ _ _) (back_join _ _ _))
    intro p hp
    rw [mem_cylinder,front_join]
    exact (mem_product.mp hp).1
  rw [he,card_product,card_univ,card_point]

abbrev Fast (d r j : ℕ) := {I : Point d // j+1+I.card ≤ r}

theorem fast_size (d r j : ℕ) :
    (Fintype.card (Fast d r j):ℝ) =
      Overlap.rate d ((r:ℤ)-(j+1:ℕ)) * N d := by
  have h := Overlap.fair_powerset (univ : Finset (Fin d)) (Overlap.ball ((r:ℤ)-(j+1:ℕ)))
  rw [card_univ,Fintype.card_fin,powerset_univ] at h
  rw [Overlap.rate,h]
  have hn : (N d:ℝ) = 2^d := by simp [N]
  rw [hn,div_mul_cancel₀ _ (by positivity)]
  unfold Overlap.ball Fast
  rw [sum_boole,Fintype.card_subtype]
  congr 2
  ext I
  simp only [mem_filter,mem_univ,true_and]
  omega

/-- Coefficients of order at most j vanish outside the same label
set as the lifted polynomial. -/
theorem low_coeff (Z P : Finset (Point b))
    (h : Point (m-b) → Point b → Bit) (hh : admissible (m:=m) (b:=b) r h)
    (hz : ∀ x ∉ Z ∪ P, ∀ y, zeta (fun I => h I x) y = 0)
    (I : Point (m-b)) (hi : ¬ j+1+I.card ≤ r) :
    ∃ a : LinearMap.ker (test j (Z ∪ P)ᶜ), eval a.val = h I := by
  obtain ⟨a,ha⟩ := mem_rm.mp (raise (hh I).1 (show r-I.card ≤ j by omega))
  have hk : a ∈ LinearMap.ker (test j (Z ∪ P)ᶜ) := by
    apply mem_test_ker.mpr
    intro x hx
    rw [ha]
    exact zeta_zero (hz x (mem_compl.mp hx)) I
  exact ⟨⟨a,hk⟩,ha⟩

theorem supported_count (hb : b ≤ m) (Z P : Finset (Point b)) (r j : ℕ) :
    minorRank r (cylinder hb (Z ∪ P))ᶜ (cylinder hb Z) ≤
      N (m-b) * defect j (Z ∪ P)ᶜ + Fintype.card (Fast (m-b) r j) * Z.card := by
  let L := LinearMap.ker (test j (Z ∪ P)ᶜ)
  let X := ((Point (m-b)) → L) × (Fast (m-b) r j → ↥Z → Bit)
  let U := cylinder hb Z
  let D := (cylinder hb (Z ∪ P))ᶜ
  let V := LinearMap.range ((test r U).domRestrict (LinearMap.ker (test r D)))
  let g : X → (↥U → Bit) := fun c z =>
    zeta (fun I => if hi : j+1+I.card ≤ r then
          c.2 ⟨I,hi⟩ ⟨front hb z.val,(mem_cylinder _ _ _).mp z.property⟩
        else eval (c.1 I).val (front hb z.val)) (back b z.val)
  have he : Module.finrank Bit X =
      N (m-b) * defect j (Z ∪ P)ᶜ + Fintype.card (Fast (m-b) r j) * Z.card := by
    unfold X
    rw [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi_fintype]
    simp only [Module.finrank_pi,Fintype.card_coe,sum_const,card_univ,smul_eq_mul,card_point]
    rfl
  rw [minorRank_eq,← he]
  apply dim_cover (V:=↥V) (fun v => v.val) Subtype.val_injective g
  intro v
  obtain ⟨a,ha⟩ := v.property
  obtain ⟨h,hh,hh'⟩ := expand hb (mem_rm.mpr
    (show ∃ u : Message m r, eval u = eval a.val from ⟨a.val,rfl⟩))
  have hz : ∀ x ∉ Z ∪ P, ∀ y, zeta (fun I => h I x) y = 0 := by
    intro x hx y
    rw [← hh']
    apply mem_test_ker.mp a.property
    rw [mem_compl,mem_cylinder,front_join]
    exact hx
  have hc (I : Point (m-b)) : ∃ c : L, ¬ j+1+I.card ≤ r → eval c.val = h I := by
    by_cases hI : j+1+I.card ≤ r
    · exact ⟨0,fun h' => False.elim (h' hI)⟩
    obtain ⟨c,he⟩ := low_coeff Z P h hh hz I hI
    exact ⟨c,fun _ => he⟩
  let c : X := ⟨fun I => Classical.choose (hc I),fun I x => h I.val x.val⟩
  refine ⟨c,?_⟩
  funext z
  rw [← ha]
  change g c z = eval a.val z.val
  have hm := hh' (front hb z.val) (back b z.val)
  rw [join_proj] at hm
  rw [hm]
  unfold g
  congr 1
  funext I
  split
  next => rfl
  next hI => exact congrFun (Classical.choose_spec (hc I) hI) _

/-- Small unions of fibers. The high-order contribution is
measured exactly by the binomial tail on the free cube. -/
theorem small_union (hb : b ≤ m) (Z P : Finset (Point b)) (r j : ℕ)
    {w : ℝ} (h : (defect j (Z ∪ P)ᶜ:ℝ) ≤ w * Z.card) :
    (minorRank r (cylinder hb (Z ∪ P))ᶜ (cylinder hb Z):ℝ) ≤
      (w + Overlap.rate (m-b) ((r:ℤ)-(j+1:ℕ))) * (cylinder hb Z).card := by
  have hh := (Nat.cast_le (α:=ℝ)).mpr (supported_count hb Z P r j)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,fast_size] at hh
  rw [cylinder_card,Nat.cast_mul]
  linarith only [hh,mul_le_mul_of_nonneg_left h (N_pos_cast (m-b)).le]

end
end RM.Cut
