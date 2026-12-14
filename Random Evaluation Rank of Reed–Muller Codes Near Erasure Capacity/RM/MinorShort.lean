import RM.MinorMarks

namespace RM.Coarse
open Finset History Support Pivotal History.Dependency
open scoped symmDiff
noncomputable section
namespace Piece
variable {m b : ℕ} (A : Piece m b)

theorem shift_active {x y : Point m}
    (h : ∀ j : Fin m, j.val < b → (j ∈ x ↔ j ∈ y)) (O : Finset (Point m))
    (hx : active (A.code A.r) O x) :
    active (A.code A.r) (translate (x ∆ y) O) y := by
  let z := x ∆ y
  have he (v : Point m) : ∀ j : Fin m, j.val < b → (j ∈ v ∆ z ↔ j ∈ v) := by
    intro j hj
    simp [z,mem_symmDiff,h j hj]
  change active _ _ _
  apply mem_live.mp
  apply A.mem_V.mpr
  have hh := A.mem_V.mp (mem_live.mpr hx)
  obtain ⟨w,⟨hw,hO⟩,hne⟩ := hh.2
  have hxy : y ∆ z = x := by unfold z; rw [symmDiff_comm x y,symmDiff_symmDiff_cancel_left]
  refine ⟨A.free _ _ h hh.1,_,⟨rm_shift hw z,?_⟩,by simpa only [hxy]⟩
  intro v hv
  apply hO
  rcases mem_union.mp hv with hv|hv
  · exact mem_union_left _ (A.zero _ _ (fun j hj => (he v j hj).symm) hv)
  · obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
    apply mem_union_right
    refine mem_inter.mpr ⟨?_,A.free _ _ (fun j hj => (he v j hj).symm) h₂⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h₁
    simpa only [z,symmDiff_symmDiff_cancel_right]

theorem hit_shift {x y : Point m}
    (h : ∀ j : Fin m, j.val < b → (j ∈ x ↔ j ∈ y)) (p : ℝ) :
    iid p (A.hit x) = iid p (A.hit y) := by
  let z := x ∆ y
  unfold iid
  refine sum_bij' (fun O _ => translate z O) (fun O _ => translate z O)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun O _ => twice z O)
    (fun O _ => twice z O) ?_
  intro O _
  have he : active (A.code A.r) O x ↔ active (A.code A.r) (translate z O) y := by
    refine ⟨A.shift_active h O,fun hy => ?_⟩
    have hh := A.shift_active (x:=y) (y:=x) (fun j hj => (h j hj).symm) _ hy
    rwa [symmDiff_comm y x,twice] at hh
  have hcard : (translate z O).card = O.card := card_image_of_injective _ (injective z)
  simp only [mass,hcard,hit,indicatorOf]
  split_ifs <;> first | rfl | tauto

def kept (p e : ℝ) := A.U.filter fun x => e < iid p (A.hit x)
theorem kept_stable (p e : ℝ) : Stable b (A.kept p e) := by
  intro x y he hx
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨A.free _ _ he hx,hh.trans_eq (A.hit_shift he p)⟩

theorem projection_mask {T : Finset (Point m)} (ht : T ⊆ A.U) (hs : Stable b T)
    (O : Finset (Point m)) :
    A.Y O ≤ (A.shorten T ht hs).Y O + ∑ x ∈ A.U \ T, A.hit x O := by
  classical
  let D := A.Z ∪ (O ∩ A.U)
  let W := (A.U \ T).filter fun x => active (A.code A.r) O x
  have he : ∑ x ∈ A.U \ T, A.hit x O = (W.card:ℝ) := by
    unfold hit indicatorOf W
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  have hk : LinearMap.ker (test A.r (D ∪ W)) ≤ LinearMap.ker (test A.r (D ∪ (A.U \ T))) := by
    intro w hw
    have hh := mem_test_ker.mp hw
    have hd : ∀ y ∈ D, eval w y = 0 := fun y hy => hh y (mem_union_left _ hy)
    apply mem_test_ker.mpr
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact hd _ hx
    by_contra hn
    have hv : x ∈ A.V O := A.mem_V.mpr
      ⟨(mem_sdiff.mp hx).1,eval w,⟨mem_rm.mpr ⟨w,rfl⟩,hd⟩,hn⟩
    exact hn (hh x (mem_union_right _ (mem_filter.mpr ⟨hx,mem_live.mp hv⟩)))
  have hd : defect A.r (D ∪ W) ≤ defect A.r (D ∪ (A.U \ T)) := Submodule.finrank_mono hk
  have h₁ := rank_nullity A.r (D ∪ W)
  have h₂ := rank_nullity A.r (D ∪ (A.U \ T))
  have h₃ := minor_le_card A.r D W
  unfold minorRank at h₃
  have hh : (obsRank A.r (D ∪ (A.U \ T)):ℝ) ≤ obsRank A.r D + (W.card:ℝ) := by
    exact_mod_cast (by omega : obsRank A.r (D ∪ (A.U \ T)) ≤ obsRank A.r D + W.card)
  have h₄ : (A.Z ∪ (A.U \ T)) ∪ T = A.Z ∪ A.U := by rw [union_assoc,sdiff_union_of_subset ht]
  have h₅ : (A.Z ∪ (A.U \ T)) ∪ (O ∩ T) = D ∪ (A.U \ T) := by
    ext x
    simp only [D,mem_union,mem_inter,mem_sdiff]
    have h := fun h : x ∈ T => ht h
    tauto
  simp only [Y,residualDim,rank_diff,shorten,h₄,h₅]
  unfold D at *
  linarith only [hh]

theorem short_mean {q e : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ e) :
    let T := A.kept q e
    let B := A.shorten T (filter_subset _ _) (A.kept_stable q e)
    A.J q ≤ B.J q + e*A.n := by
  let T := A.kept q e
  let B := A.shorten T (filter_subset _ _) (A.kept_stable q e)
  have hh : iid q A.Y ≤ iid q B.Y + ∑ x ∈ A.U \ T, iid q (A.hit x) := by
    unfold iid
    rw [sum_comm (s:=A.U \ T),← sum_add_distrib]
    apply sum_le_sum
    intro O _
    rw [← mul_sum,← mul_add]
    exact mul_le_mul_of_nonneg_left (A.projection_mask _ _ O) (mass_nonneg hq.1 hq.2 O)
  rw [padded,padded] at hh
  apply hh.trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _x ∈ A.U \ T, e := by
      exact sum_le_sum fun x hx => le_of_not_gt fun h =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    _ ≤ e*A.n := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) he

end Piece
end
end RM.Coarse
