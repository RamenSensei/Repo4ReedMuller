import RM.CutAtom
import RM.CutPairRank

/-! A shear matching only opposite halves suffices. For each cross-half
pair the chance of coincidence in the projection is at most 2⁻ᵈ. -/
namespace RM.Cut
open Finset FiberProduct
noncomputable section

variable {d m r : ℕ}

abbrev PairMat (d : ℕ) := Mat d (d+1-d)

def pairs (O : Finset (Point (d+1))) := leftSide O ×ˢ rightSide O

theorem shear_last (A : PairMat d) (x : Point (d+1)) :
    lastBit d ∈ shear (Nat.le_succ d) A x ↔ lastBit d ∈ x := by
  let i : Fin (d+1-d) := ⟨0,by omega⟩
  have he : offset d i = lastBit d := Fin.ext rfl
  have h := shear_bit_high (Nat.le_succ d) A x i
  rw [he] at h
  by_cases hx : lastBit d ∈ x <;> by_cases hy : lastBit d ∈ shear (Nat.le_succ d) A x <;>
    simp [bit,hx,hy] at h ⊢

theorem doubled_le (A : PairMat d) (O : Finset (Point (d+1))) :
    (doubled (O.image (shear (Nat.le_succ d) A))).card ≤
      ((pairs O).filter fun z => A ∈ collisions (Nat.le_succ d) z.1 z.2).card := by
  let I := (pairs O).filter fun z => A ∈ collisions (Nat.le_succ d) z.1 z.2
  let f := fun z : Point (d+1) × Point (d+1) => shearLabel (Nat.le_succ d) A z.1
  apply le_trans _ (card_image_le (s:=I) (f:=f))
  apply card_le_card
  intro x hx
  obtain ⟨l,r⟩ := mem_inter.mp hx
  obtain ⟨u,hu,hu'⟩ := mem_image.mp l
  obtain ⟨v,hv,hv'⟩ := mem_image.mp r
  obtain ⟨hu,hl⟩ := mem_filter.mp hu
  obtain ⟨hv,hr⟩ := mem_filter.mp hv
  obtain ⟨u,ku,rfl⟩ := mem_image.mp hu
  obtain ⟨v,kv,rfl⟩ := mem_image.mp hv
  rw [shear_last] at hl hr
  simp only [proj,front_shear] at hu' hv'
  exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨ku,hl⟩,mem_filter.mpr ⟨kv,hr⟩⟩,
    mem_filter.mpr ⟨mem_univ _,hu'.trans hv'.symm⟩⟩,hu'⟩

theorem shear_average (O : Finset (Point (d+1))) :
    ∃ A : PairMat d, (doubled (O.image (shear (Nat.le_succ d) A))).card * N d ≤
      (pairs O).card := by
  have hs : (∑ A : PairMat d, (doubled (O.image (shear (Nat.le_succ d) A))).card * N d)
      ≤ ∑ _A : PairMat d, (pairs O).card := by
    calc
      _ ≤ ∑ A : PairMat d, ∑ z ∈ pairs O,
          if A ∈ collisions (Nat.le_succ d) z.1 z.2 then N d else 0 := by
        refine sum_le_sum fun A _ => ?_
        rw [← sum_filter,sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (doubled_le A O)
      _ ≤ ∑ _z ∈ pairs O, Fintype.card (PairMat d) := by
        rw [sum_comm]
        refine sum_le_sum fun z hz => ?_
        have hne : z.1 ≠ z.2 := by
          intro h
          have hl := (mem_filter.mp (mem_product.mp hz).1).2
          have hr := (mem_filter.mp (mem_product.mp hz).2).2
          rw [h] at hl
          exact hl hr
        rw [← sum_filter,sum_const,smul_eq_mul]
        have he (S : Finset (PairMat d)) : univ.filter (fun A => A ∈ S) = S := by ext; simp
        rw [he]
        exact collision_card _ _ _ hne
      _ = _ := by rw [sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,mul_comm]
  obtain ⟨A,_,hA⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨A,hA⟩

theorem few_pairs (O : Finset (Point (d+1))) :
    ∃ S : Finset (Point (d+1)), S.card = O.card ∧ obsRank r S ≤ obsRank r O ∧
      2 * ((doubled S).card : ℝ) * N (d+1) ≤ (O.card:ℝ)^2 := by
  obtain ⟨A,ha⟩ := shear_average O
  let S := O.image (shear (Nat.le_succ d) A)
  refine ⟨S,card_image_of_injective _ (shear_involutive _ _).injective,
    rank_image (shear_affine _ _) _,?_⟩
  have hc : ((doubled S).card:ℝ) * N d ≤ (leftSide O).card * ((rightSide O).card:ℝ) := by
    rw [pairs,card_product] at ha
    exact_mod_cast ha
  have he : ((rightSide O).card:ℝ) + (leftSide O).card = O.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=O) (fun u => lastBit d ∈ u)
  have hn : (N (d+1) : ℝ) = N d * (2:ℝ) := by simp [N,pow_succ]
  rw [hn,← he]
  nlinarith only [hc,sq_nonneg (((leftSide O).card:ℝ)-(rightSide O).card)]

theorem pair_surplus (hr : r < m) (O : Finset (Point m)) :
    rate m r * O.card + (balance m r / (2*m)) * O.card * (1-(O.card:ℝ)/N m) ≤
      (obsRank r O : ℝ) := by
  cases m with
  | zero => omega
  | succ d =>
    obtain ⟨S,he,hk,hd⟩ := few_pairs (r:=r) O
    let l := Overlap.rate d r
    let s := Overlap.rate d ((r:ℤ)-1)
    have h₀ : (l+s)/2 = rate (d+1) r := (one_step d r).symm.trans (cast_rate _ _)
    have h₁ : balance (d+1) r ≤ (d+1:ℝ)*(l-s) := atom_bound (Nat.le_of_lt_succ hr)
    have h₂ : l*(occupied S).card ≤ (obsRank r (occupied S):ℝ) := by
      unfold l
      rw [cast_rate]
      exact homogeneous _ _
    have h₃ : s*(doubled S).card ≤ (testRank d ((r:ℤ)-1) (doubled S):ℝ) :=
      homogeneous_test _ _
    have h₄ : (obsRank r (occupied S):ℝ) + testRank d ((r:ℤ)-1) (doubled S) ≤
        (obsRank r O:ℝ) := by exact_mod_cast (pair_rank r S).trans hk
    have hc : ((occupied S).card:ℝ) + (doubled S).card = O.card := by
      exact_mod_cast (pair_card S).trans he
    have hp : 0 ≤ l-s := by unfold l s; rw [atom_diff]; positivity
    have hm : 0 < (N (d+1):ℝ) := N_pos_cast _
    have hsize : (O.card:ℝ) ≤ N (d+1) := by
      exact_mod_cast (card_le_univ O).trans_eq (card_point _)
    have hf : 0 ≤ (O.card:ℝ) * (1-(O.card:ℝ)/N (d+1)) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((div_le_one hm).mpr hsize))
    have hg : (O.card:ℝ) * (1-(O.card:ℝ)/N (d+1)) ≤ O.card - 2*((doubled S).card:ℝ) := by
      rw [mul_sub,mul_one,← mul_div_assoc]
      exact sub_le_sub_left ((le_div_iff₀ hm).mpr (by rw [← sq]; exact hd)) _
    have hq : balance (d+1) r / (2*((d+1:ℕ):ℝ)) ≤ (l-s)/2 := by
      rw [Nat.cast_add,Nat.cast_one,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [h₁]
    have hcost := (mul_le_mul_of_nonneg_right hq hf).trans
      (mul_le_mul_of_nonneg_left hg (div_nonneg hp (by norm_num)))
    rw [← h₀]
    linarith only [h₂,h₃,h₄,congrArg (fun z : ℝ => l*z) hc,hcost]

end
end RM.Cut
