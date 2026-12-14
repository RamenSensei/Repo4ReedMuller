import RM.Sampling
namespace RM
open Finset
noncomputable section
variable {E : Type}

def indicatorOf (A : Finset E → Prop) (O : Finset E) : ℝ := by
  classical
  exact if A O then 1 else 0

theorem ind_nonneg (A : Finset E → Prop) (O : Finset E) : 0 ≤ indicatorOf A O := by
  unfold indicatorOf
  split <;> norm_num

theorem ind_anti {A : Finset E → Prop} (h : ∀ S T, S ⊆ T → A T → A S) :
    Antitone (indicatorOf A) := by
  intro S T hst
  unfold indicatorOf
  split
  next ht => rw [if_pos (h S T hst ht)]
  next => split <;> norm_num

theorem iid_union [Fintype E] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {A : Finset E → Prop}
    (B : E → Finset E → Prop) (hin : ∀ O, A O → ∃ i, B i O) :
    iid p (indicatorOf A) ≤ ∑ i, iid p (indicatorOf (B i)) := by
  classical
  unfold iid
  rw [sum_comm]
  refine sum_le_sum fun O _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp hp' O)
  by_cases ha : A O
  · obtain ⟨i,hi⟩ := hin O ha
    apply le_trans _ (single_le_sum (f := fun j => indicatorOf (B j) O)
      (fun j _ => ind_nonneg _ _) (mem_univ i))
    simp [indicatorOf, ha, hi]
  · have h : indicatorOf A O = 0 := by simp [indicatorOf,ha]
    rw [h]
    exact sum_nonneg fun _ _ => ind_nonneg _ _
end
end RM
