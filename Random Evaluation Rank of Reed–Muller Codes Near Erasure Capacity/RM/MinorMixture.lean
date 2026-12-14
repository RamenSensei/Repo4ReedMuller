import RM.MinorSchedule
import RM.Window

/-! A common mixture at all orders. Eliminate one label at a time
and use the first degree that isolates the label. -/
namespace RM.Coarse
open Finset History FiberProduct Cut
noncomputable section

variable {m b : ℕ}

theorem Stable.form {X : Finset (Point m)} (h : Stable b X) (hb : b ≤ m) :
    cylinder hb (X.image (front hb)) = X := by
  ext x
  rw [mem_cylinder]
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    refine h y x ?_ hy
    intro j hj
    let i : Fin b := ⟨j.val,hj⟩
    have hh : i ∈ front hb y ↔ i ∈ front hb x := by rw [he]
    simpa only [front,mem_filter,mem_univ,true_and,show Fin.castLE hb i = j from Fin.ext rfl] using hh
  · exact mem_image_of_mem _

theorem cylinder_insert (hb : b ≤ m) (x : Point b) (T : Finset (Point b)) :
    cylinder hb (insert x T) = cylinder hb T ∪ (univ.image (join hb x)) := by
  ext y
  simp only [mem_cylinder,mem_insert,mem_union,mem_image,mem_univ,true_and]
  constructor
  · rintro (he|h)
    · exact Or.inr ⟨back b y,by rw [← he,join_proj]⟩
    · exact Or.inl h
  · rintro (h|⟨z,rfl⟩)
    · exact Or.inr h
    · exact Or.inl (front_join _ _ _)

theorem cylinder_step (hb : b ≤ m) (x : Point b) (Z T : Finset (Point b))
    (hx : x ∉ Z) (ht : x ∉ T) :
    ∃ t : ℕ, ∀ s : ℕ, (minorRank s (cylinder hb Z) (cylinder hb (insert x T)):ℝ) =
      minorRank s (cylinder hb Z) (cylinder hb T) +
        N (m-b) * Overlap.rate (m-b) ((s:ℤ)-t) := by
  let P := fun u => u ∉ Z ∪ T
  obtain ⟨t,hf,_⟩ := first_exists P x (by simp [P,hx,ht])
  let D := cylinder hb Z ∪ cylinder hb T
  have hd (z : Point m) : z ∈ D ↔ ¬ P (front hb z) := by simp [D,P]; tauto
  refine ⟨t,fun s => ?_⟩
  have hu := slice_rank hb hf s D hd univ
  unfold D at hu
  rw [← FiberMinor.primal,← cylinder_insert] at hu
  have he := (minor_changes s (cylinder hb Z)
    (show cylinder hb T ⊆ cylinder hb (insert x T) by
      rw [cylinder_insert]; exact subset_union_left)).1
  have hh : minorRank s (cylinder hb Z) (cylinder hb (insert x T)) =
      minorRank s (cylinder hb Z) (cylinder hb T) + testRank (m-b) ((s:ℤ)-t) univ := by omega
  rw [hh,Nat.cast_add,← full_rate,mul_div_cancel₀ _ (N_pos_cast _).ne']

theorem eliminate (hb : b ≤ m) (Z T : Finset (Point b)) (hd : Disjoint Z T) :
    ∃ f : Point b → ℕ, ∀ s : ℕ, (minorRank s (cylinder hb Z) (cylinder hb T):ℝ) =
      N (m-b) * ∑ x ∈ T, Overlap.rate (m-b) ((s:ℤ)-f x) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ => by simp [cylinder,minorRank]⟩
  | @insert x T hx ih =>
    obtain ⟨h₁,h₂⟩ := disjoint_insert_right.mp hd
    obtain ⟨f,hf⟩ := ih h₂
    obtain ⟨t,ht⟩ := cylinder_step hb x Z T h₁ hx
    let g := fun y => if y = x then t else f y
    refine ⟨g,fun s => ?_⟩
    have hh : (∑ y ∈ T, Overlap.rate (m-b) ((s:ℤ)-g y)) =
        ∑ y ∈ T, Overlap.rate (m-b) ((s:ℤ)-f y) := by
      exact sum_congr rfl fun y hy => by simp [g,show y ≠ x from fun he => hx (he ▸ hy)]
    rw [ht,hf,sum_insert hx,hh,show g x = t by simp [g]]
    ring

namespace Piece
variable (A : Piece m b)

def R (s : ℕ) := (minorRank s A.Z A.U:ℝ)

theorem mixture (hb : b ≤ m) :
    ∃ (T : Finset (Point b)) (f : Point b → ℕ),
      A.n = N (m-b) * (T.card:ℝ) ∧ ∀ s : ℕ, A.R s =
        N (m-b) * ∑ x ∈ T, Overlap.rate (m-b) ((s:ℤ)-f x) := by
  let Z := A.Z.image (front hb)
  let T := A.U.image (front hb)
  have he : cylinder hb Z = A.Z := A.zero.form hb
  have he' : cylinder hb T = A.U := A.free.form hb
  have hd : Disjoint Z T := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    have h₀ (S : Finset (Point b)) (h : x ∈ S) : join hb x ∅ ∈ cylinder hb S := by simp [h]
    exact disjoint_left.mp A.dis (he ▸ h₀ Z hx) (he' ▸ h₀ T hx')
  obtain ⟨f,hf⟩ := eliminate hb Z T hd
  rw [he,he'] at hf
  refine ⟨T,f,?_,hf⟩
  rw [n,← he',cylinder_card,Nat.cast_mul,mul_comm]

theorem checks_eq {t : ℕ} (ht : A.r+t < m) : A.checks t = A.n - A.R (A.r+t) := by
  have hh := FiberMinor.dual_drop ht A.Z A.U A.U (Subset.refl _) A.dis
  rw [show A.U \ A.U = ∅ from Finset.sdiff_self _,
    show minorRank (A.r+t) A.Z ∅ = 0 by simp [minorRank],add_zero] at hh
  rw [checks,P,← hh,Nat.cast_sub (minor_le_card _ _ _)]
  rfl

theorem checks_dual {t : ℕ} (_h : A.Room t) : A.dual.checks t = A.R (A.r-t) := by
  have hx : m-1-(A.dual.r+t) = A.r-t := by
    change m-1-(m-1-A.r+t) = _
    have := A.hr
    omega
  rw [checks,hx,dual_P,dual_U]
  rfl

theorem control {t : ℕ} {a β p : ℝ} (hb : b ≤ m) (ha : a = min p (1-p))
    (h₀ : 0 ≤ a) (hβ : 2*β ≤ a^2/100)
    (hpair : ∀ j : ℤ, p*(1-Overlap.rate (m-b) (j+t))+(1-p)*Overlap.rate (m-b) (j-t) ≥
      p*(1-p)+a^2/100)
    (hup : ∀ j : ℤ, 1-Overlap.rate (m-b) (j+t) ≥ (1-Overlap.rate (m-b) j)*a/2-a^2/4) :
    Control m b t p β := by
  constructor
  · intro B ht
    obtain ⟨T,f,hn,hf⟩ := B.mixture hb
    have hr : t ≤ B.r := by
      have hh := ht.2
      change m-1-B.r+t < m at hh
      have := B.hr
      omega
    let L := fun (s : ℕ) x => Overlap.rate (m-b) ((s:ℤ)-(f x:ℤ))
    have hh (x : Point b) : p*(1-p)+2*β ≤
        p*(1-L (B.r+t) x)+(1-p)*L (B.r-t:ℕ) x := by
      have he := hpair ((B.r:ℤ)-f x)
      simp only [L,Nat.cast_add,Nat.cast_sub hr]
      rw [show (B.r:ℤ)+t-f x = (B.r:ℤ)-f x+t by ring,
        show (B.r:ℤ)-t-f x = (B.r:ℤ)-f x-t by ring]
      exact (add_le_add le_rfl hβ).trans he
    have hs := sum_le_sum (s:=T) fun x _ => hh x
    simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_sub_distrib,mul_one] at hs
    rw [B.checks_eq ht.1,B.checks_dual ht,hf,hf,hn]
    unfold L at hs
    linarith only [mul_le_mul_of_nonneg_left hs (N_pos_cast (m-b)).le]
  · intro B ht hcut
    obtain ⟨T,f,hn,hf⟩ := B.mixture hb
    have hc : B.R B.r ≤ p * B.n := by
      have hh := hcut _ (Subset.refl _)
      rw [k,residualDim,show B.U \ B.U = ∅ from Finset.sdiff_self _,
        show B.rank ∅ = 0 by simp [rank_diff],sub_zero] at hh
      exact hh
    have hd : B.n * a ≤ B.n - B.R B.r := by
      have h := mul_le_mul_of_nonneg_left (ha.le.trans (min_le_right _ _))
        (show 0 ≤ B.n from Nat.cast_nonneg _)
      linarith only [h,hc]
    have hu : (B.n - B.R B.r)*a/2 - B.n*a^2/4 ≤ B.checks t := by
      have hh (x : Point b) := hup ((B.r:ℤ)-f x)
      have hs := sum_le_sum (s:=T) fun x _ => hh x
      simp only [sum_const,nsmul_eq_mul,sum_sub_distrib,mul_one,div_eq_mul_inv,← sum_mul] at hs
      rw [B.checks_eq ht.1,hf,hf,hn]
      simp only [Nat.cast_add,show ∀ x : ℤ, (B.r:ℤ)+t-x = (B.r:ℤ)-x+t by intro x; ring]
      simp only [← div_eq_mul_inv] at hs
      linarith only [mul_le_mul_of_nonneg_left hs (N_pos_cast (m-b)).le]
    have hnn : 0 ≤ B.n := Nat.cast_nonneg _
    linarith only [hu,mul_le_mul_of_nonneg_right hd h₀,mul_le_mul_of_nonneg_right hβ hnn,
      mul_nonneg hnn (sq_nonneg a)]

end Piece
end
end RM.Coarse
