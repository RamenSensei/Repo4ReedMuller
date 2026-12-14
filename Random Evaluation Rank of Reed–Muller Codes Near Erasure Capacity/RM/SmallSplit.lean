import RM.FiberProduct

/-!
Split off a single coordinate. The difference of the two sections of
a shortened word has one less degree and is supported in their union.
The kernel of the difference restricts injectively to the intersection.
-/
namespace RM.Small
open Finset Module Pivotal FiberProduct
noncomputable section

variable {b j : ℕ}

abbrev Last (b : ℕ) := Point (b+1-b)
abbrev Cube (b : ℕ) := Point (b+1)

def side (S : Finset (Cube b)) (y : Last b) : Finset (Point b) :=
  univ.filter (fun x => FiberProduct.join (Nat.le_succ b) x y ∈ S)

private theorem side_mem (S : Finset (Cube b)) (y : Last b) (x : Point b) :
    x ∈ side S y ↔ FiberProduct.join (Nat.le_succ b) x y ∈ S := by
  simp [side]

private theorem last_card (b : ℕ) : (univ : Last b).card = 1 := by
  rw [card_univ, Fintype.card_fin]; omega

private theorem last_cases (y : Last b) : y = ∅ ∨ y = univ := by
  by_cases h : y = ∅
  · exact Or.inl h
  · have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have hu := card_le_univ y
    rw [Fintype.card_fin] at hu
    exact Or.inr (eq_univ_of_card _ (by rw [Fintype.card_fin]; omega))

private theorem last_distinct (b : ℕ) : (∅ : Last b) ≠ univ := by
  intro he
  have hc := last_card b
  rw [← he, card_empty] at hc
  contradiction

private theorem last_set (b : ℕ) : (univ : Finset (Last b)) = {∅, univ} := by
  ext y
  simp [last_cases y]

theorem side_card (S : Finset (Cube b)) :
    (side S ∅).card + (side S univ).card = S.card := by
  let f (z : Cube b) : ℕ := if z ∈ S then 1 else 0
  have he : ∑ z, f z = S.card := by
    unfold f
    rw [← sum_filter]
    simp
  rw [← Equiv.sum_comp (pairEquiv (Nat.le_succ b)), Fintype.sum_prod_type] at he
  rw [last_set b, sum_pair (last_distinct b)] at he
  simpa only [side, f, pairEquiv, Equiv.coe_fn_mk, ← sum_filter, sum_const,
    smul_eq_mul, mul_one] using he

def supported (j : ℕ) (S : Finset (Point b)) :=
  LinearMap.range ((evaluate b j).domRestrict (LinearMap.ker (test j Sᶜ)))

theorem mem_supported {S : Finset (Point b)} {w : Point b → Bit} :
    w ∈ supported j S ↔ w ∈ rm b j ∧ ∀ x, x ∉ S → w x = 0 := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨mem_rm.mpr ⟨a.val,rfl⟩,
      fun x hx => mem_test_ker.mp a.property x (mem_compl.mpr hx)⟩
  · rintro ⟨hw,hz⟩
    obtain ⟨a,rfl⟩ := mem_rm.mp hw
    exact ⟨⟨a,mem_test_ker.mpr fun x hx => hz x (mem_compl.mp hx)⟩,rfl⟩

theorem dimension (j : ℕ) (S : Finset (Point b)) :
    finrank Bit (supported j S) = defect j Sᶜ := by
  apply LinearMap.finrank_range_of_inj
  intro a c he
  apply Subtype.ext
  apply (defect_zero_iff j _).mp (full b j)
  funext x
  exact congrFun (show eval a.val = eval c.val from he) x.val

private def half (w : Cube b → Bit) (y : Last b) (x : Point b) :=
  w (FiberProduct.join (Nat.le_succ b) x y)

private theorem degrees {w : Cube b → Bit} (hw : w ∈ rm (b+1) j) :
    half w ∅ ∈ rm b j ∧ (half w univ - half w ∅) ∈ rm b (j-1) ∧
    (j = 0 → half w univ - half w ∅ = 0) := by
  obtain ⟨f,hf,he⟩ := expand (Nat.le_succ b) hw
  have h₀ : half w ∅ = f ∅ := by
    funext x
    rw [half,he,zeta,last_set b,sum_pair (last_distinct b)]
    simp [Ne.symm (last_distinct b)]
  have h₁ : half w univ - half w ∅ = f univ := by
    rw [h₀]
    funext x
    rw [Pi.sub_apply,half,he,zeta,last_set b,sum_pair (last_distinct b)]
    simp
  rw [h₁,h₀]
  have hu := hf univ
  rw [last_card] at hu
  exact ⟨by simpa using (hf ∅).1,hu.1,fun hz => hu.2 (by omega)⟩

private def delta (j : ℕ) (S : Finset (Cube b)) :
    supported j S →ₗ[Bit] (Point b → Bit) where
  toFun w := half w.val univ - half w.val ∅
  map_add' w u := by ext x; simp [half]; ring
  map_smul' c w := by ext x; simp [half,mul_sub]

private theorem diff_range (j : ℕ) (S : Finset (Cube b)) :
    LinearMap.range (delta j S) ≤ supported (j-1) (side S ∅ ∪ side S univ) := by
  rintro _ ⟨w,rfl⟩
  obtain ⟨hw,hz⟩ := mem_supported.mp w.property
  refine mem_supported.mpr ⟨(degrees hw).2.1,fun x hx => ?_⟩
  simp only [mem_union,side_mem] at hx
  change half w.val univ x - half w.val ∅ x = 0
  rw [half,half,hz _ (fun h => hx (Or.inr h)),hz _ (fun h => hx (Or.inl h)),sub_zero]

private theorem diff_dim (j : ℕ) (S : Finset (Cube b)) :
    finrank Bit (LinearMap.range (delta j S)) ≤
      if j = 0 then 0 else defect (j-1) (side S ∅ ∪ side S univ)ᶜ := by
  split
  next hj =>
    apply Nat.le_zero.mpr
    apply Submodule.finrank_eq_zero.mpr
    apply eq_bot_iff.mpr
    rintro _ ⟨w,rfl⟩
    exact (degrees (mem_supported.mp w.property).1).2.2 hj
  next =>
    rw [← dimension]
    exact Submodule.finrank_mono (diff_range j S)

private def common (j : ℕ) (S : Finset (Cube b)) :
    LinearMap.ker (delta j S) →ₗ[Bit] (Point b → Bit) where
  toFun w := half w.val.val ∅
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem eq_halves {S : Finset (Cube b)} (w : LinearMap.ker (delta j S)) :
    half w.val.val univ = half w.val.val ∅ :=
  sub_eq_zero.mp (LinearMap.mem_ker.mp w.property)

private theorem common_inj (j : ℕ) (S : Finset (Cube b)) :
    Function.Injective (common j S) := by
  intro u w hw
  apply Subtype.ext
  apply Subtype.ext
  funext z
  have he (y : Last b) : half u.val.val y = half w.val.val y := by
    rcases last_cases y with rfl | rfl
    · exact hw
    · rw [eq_halves u,eq_halves w]
      exact hw
  simpa only [half,join_proj] using congrFun (he (back b z)) (front (Nat.le_succ b) z)

private theorem common_dim (j : ℕ) (S : Finset (Cube b)) :
    finrank Bit (LinearMap.ker (delta j S)) ≤ defect j (side S ∅ ∩ side S univ)ᶜ := by
  rw [← LinearMap.finrank_range_of_inj (common_inj j S),← dimension]
  apply Submodule.finrank_mono
  rintro _ ⟨w,rfl⟩
  obtain ⟨hw,hz⟩ := mem_supported.mp w.val.property
  refine mem_supported.mpr ⟨(degrees hw).1,fun x hx => ?_⟩
  simp only [mem_inter,side_mem] at hx
  change half w.val.val ∅ x = 0
  by_cases h : FiberProduct.join (Nat.le_succ b) x ∅ ∈ S
  · rw [← eq_halves w]
    exact hz _ (fun h' => hx ⟨h,h'⟩)
  · exact hz _ h

theorem split (j : ℕ) (S : Finset (Cube b)) :
    defect j Sᶜ ≤ (if j = 0 then 0 else defect (j-1) (side S ∅ ∪ side S univ)ᶜ) +
      defect j (side S ∅ ∩ side S univ)ᶜ := by
  rw [← dimension, ← (delta j S).finrank_range_add_finrank_ker]
  exact Nat.add_le_add (diff_dim _ _) (common_dim _ _)

end
end RM.Small

