import RM.MinorSpace

/-! Mark inequalities for a genuine mixed minor. The padded code has
zero entries off U. All probabilities use the ambient product law. -/
namespace RM.Coarse
open Finset History Support Pivotal FiberProduct
noncomputable section
namespace Piece
variable {m b : ℕ} (A : Piece m b)

def code (s : ℕ) : Code (Point m) where
  carrier := {w | ∃ v ∈ rm m s, (∀ x ∈ A.Z, v x = 0) ∧ ∀ x, w x = if x ∈ A.U then v x else 0}
  zero_mem' := ⟨0,(rm m s).zero_mem,by simp,by simp⟩
  add_mem' := by
    rintro u w ⟨v,hv,hz,he⟩ ⟨v',hv',hz',he'⟩
    refine ⟨v+v',(rm m s).add_mem hv hv',fun x hx => by simp [hz x hx,hz' x hx],?_⟩
    intro x
    simp only [Pi.add_apply,he,he']
    split <;> simp
  smul_mem' := by
    rintro c u ⟨v,hv,hz,he⟩
    refine ⟨c • v,(rm m s).smul_mem _ hv,fun x hx => by simp [hz x hx],?_⟩
    intro x
    simp only [Pi.smul_apply,he]
    split <;> simp

theorem product (s t : ℕ) (u : Point m → Bit) (hu : u ∈ A.code s)
    (I : Point m) (hi : I.card ≤ t) : restrictMono id I u ∈ A.code (s+t) := by
  obtain ⟨v,hv,hz,he⟩ := hu
  refine ⟨_,rm_mul hv I hi,fun x hx => by simp [restrictMono,hz x hx],?_⟩
  intro x
  simp only [restrictMono,he]
  split_ifs <;> rfl

theorem check {s : ℕ} (hs : s < m) {v : Point m → Bit} (hv : v ∈ rm m (m-1-s))
    (hP : ∀ x ∈ A.P, v x = 0) : checkWord (A.code s) v := by
  rintro w ⟨u,hu,hz,he⟩
  have hh := (rm_dual hs v).mpr hv u hu
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ A.U
  · rw [he,if_pos hx]
  by_cases hz' : x ∈ A.Z
  · simp [he,hx,hz x hz']
  · simp [hP x ((A.mem_P x).mpr ⟨hz',hx⟩)]

def V (O : Finset (Point m)) := live (A.code A.r) O

theorem mem_V {O : Finset (Point m)} {x : Point m} :
    x ∈ A.V O ↔ x ∈ A.U ∧ active (rm m A.r) (A.Z ∪ (O ∩ A.U)) x := by
  rw [V,mem_live]
  constructor
  · rintro ⟨w,⟨⟨u,hu,hz,he⟩,hw⟩,hne⟩
    have hx : x ∈ A.U := by by_contra hn; exact hne (by simp [he,hn])
    refine ⟨hx,u,⟨hu,?_⟩,by simpa only [he,if_pos hx] using hne⟩
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact hz _ h
    · exact (if_pos (mem_inter.mp h).2).symm.trans ((he y).symm.trans (hw y (mem_inter.mp h).1))
  · rintro ⟨hx,w,⟨hw,hz⟩,hne⟩
    refine ⟨fun y => if y ∈ A.U then w y else 0,
      ⟨⟨w,hw,fun y hy => hz _ (mem_union_left _ hy),fun _ => rfl⟩,?_⟩,by simpa [hx]⟩
    intro y hy
    dsimp only
    split
    next ht => exact hz y (mem_union_right _ (mem_inter.mpr ⟨hy,ht⟩))
    next => rfl

def markF (t : ℕ) (x : Point m) := indicatorOf (mark (A.code A.r) (A.code (A.r+t)) x)
def unmarked (t : ℕ) (O : Finset (Point m)) : Finset (Point m) := by
  classical
  exact A.U.filter fun x => ¬mark (A.code A.r) (A.code (A.r+t)) x O

theorem mark_count {t : ℕ} (ht : A.r+t < m) (O : Finset (Point m)) :
    minorRank (m-1-(A.r+t)) A.P A.U ≤ (A.V O).card + (A.unmarked t O).card := by
  classical
  let d := m-1-(A.r+t)
  let W := A.V O ∪ A.unmarked t O
  have hk : LinearMap.ker (test d (A.P ∪ W)) ≤ LinearMap.ker (test d (A.P ∪ A.U)) := by
    intro a ha
    have h₀ := mem_test_ker.mp ha
    have hP : ∀ x ∈ A.P, eval a x = 0 := fun _ h => h₀ _ (mem_union_left _ h)
    have hc := A.check ht (mem_rm.mpr ⟨a,rfl⟩) hP
    apply mem_test_ker.mpr
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact hP _ h
    by_cases he : mark (A.code A.r) (A.code (A.r+t)) x O
    · exact he _ hc (fun y hy => h₀ _ (mem_union_right _ (mem_union_left _ (mem_live.mpr hy))))
    · exact h₀ x (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h,he⟩)))
  have hd : defect d (A.P ∪ W) ≤ defect d (A.P ∪ A.U) := Submodule.finrank_mono hk
  have h₁ := rank_nullity d (A.P ∪ W)
  have h₂ := rank_nullity d (A.P ∪ A.U)
  apply le_trans _ ((minor_le_card d A.P W).trans (card_union_le _ _))
  change minorRank d A.P A.U ≤ _
  unfold minorRank
  omega

def Y (O : Finset (Point m)) := A.residualDim (O ∩ A.U)
def hit (i : Point m) := indicatorOf (fun O => active (A.code A.r) O i)

theorem padded (p : ℝ) : iid p A.Y = A.J p := by
  simpa only [Y,J,iid,mass,avg,powerset_univ,card_univ] using
    Mask.keep univ A.U (subset_univ _) p A.residualDim

theorem hit_anti (x : Point m) : Antitone (A.hit x) := by
  refine ind_anti ?_
  rintro O T h ⟨w,⟨hw,hz⟩,hne⟩
  exact ⟨w,⟨hw,fun y hy => hz y (h hy)⟩,hne⟩

theorem drop (i : Point m) (O : Finset (Point m)) :
    A.hit i O ≤ A.Y O - A.Y (insert i O) := by
  have he (O : Finset (Point m)) : A.Y O = A.rank A.U + obsRank A.r A.Z -
      (K m A.r:ℝ) + mean m A.r (A.Z ∪ (O ∩ A.U)) := by
    have hh := Nat.cast_inj (R:=ℝ) |>.mpr (rank_nullity A.r (A.Z ∪ (O ∩ A.U)))
    rw [Nat.cast_add] at hh
    unfold Y residualDim mean
    rw [rank_diff _ (O ∩ A.U)]
    linarith only [hh]
  by_cases hi : i ∈ A.U
  · have hh : A.hit i O = indicatorOf (fun T => active (rm m A.r) T i)
        (A.Z ∪ (O ∩ A.U)) := by
      have hh := A.mem_V (x:=i) (O:=O)
      rw [V,mem_live,and_iff_right hi] at hh
      unfold hit indicatorOf
      split_ifs <;> first | rfl | tauto
    rw [hh,he,he,insert_inter_of_mem hi,union_insert,add_sub_add_left_eq_sub]
    exact active_defect_drop _ _
  · have hh : ¬ active (A.code A.r) O i := fun h =>
      hi (A.mem_V.mp (mem_live.mpr h)).1
    simp [hit,indicatorOf,hh,Y,insert_inter_of_notMem hi]

def loss (p : ℝ) := iid p (fun O => ∑ i, Iso.diff A.Y O i)
def support (p : ℝ) := ∑ x, iid p (A.hit x)

theorem loss_sum {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    p * A.loss p + (1-p) * A.dual.loss (1-p) = A.n * (p*(1-p)) := by
  have ha := Iso.iid_derivative p hp' A.Y
  have hb := Iso.iid_derivative (1-p) (by linarith only [hp]) A.dual.Y
  have hd := ha.sub (hb.comp p ((hasDerivAt_id p).const_sub 1))
  have he : (fun x => iid x A.Y) - (fun x => iid x A.dual.Y) ∘ (fun x : ℝ => 1 - x) =
      (fun x => A.rank A.U - id x * A.n) := by
    funext x
    simp only [Pi.sub_apply,Function.comp_apply,id_eq,A.padded,A.dual.padded,A.J_dual]
    ring
  rw [he] at hd
  have hh := hd.unique (((hasDerivAt_id p).mul_const A.n).const_sub (A.rank A.U))
  rw [sub_sub_cancel] at hh
  have h0 := sub_pos.mpr hp'
  field_simp at hh
  unfold loss
  linarith only [hh]

theorem support_le {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) : A.support p ≤ A.loss p := by
  unfold support loss iid
  rw [sum_comm]
  exact sum_le_sum fun O _ => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => A.drop i O) (mass_nonneg hp.1 hp.2 O)

theorem support_diff {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (q-p) * A.support q ≤ (1-q) * (A.J p - A.J q) := by
  rw [← A.padded p,← A.padded q]
  exact iid_difference hp hpq hq A.hit_anti A.drop

def checks (t : ℕ) : ℝ := minorRank (m-1-(A.r+t)) A.P A.U

theorem point_mark {t : ℕ} (ht : A.r+t < m) {T : Finset (Point m)}
    (hT : T ⊆ A.U) (O : Finset (Point m)) :
    A.checks t + ∑ x ∈ T, A.markF t x O ≤ A.n + ∑ x, A.hit x O := by
  classical
  have he : ∑ x, A.hit x O = ((A.V O).card:ℝ) := by
    unfold hit indicatorOf V live
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  have hh : ∑ x ∈ T, A.markF t x O ≤ ∑ x ∈ A.U, A.markF t x O :=
    sum_le_sum_of_subset_of_nonneg hT fun x _ _ => ind_nonneg _ _
  apply le_trans (add_le_add le_rfl hh)
  have hc := card_filter_add_card_filter_not (s:=A.U)
    (fun x => mark (A.code A.r) (A.code (A.r+t)) x O)
  have h₀ := A.mark_count ht O
  unfold unmarked at h₀
  unfold markF indicatorOf n checks
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (by omega : minorRank (m-1-(A.r+t)) A.P A.U +
    (A.U.filter fun x => mark (A.code A.r) (A.code (A.r+t)) x O).card ≤
      A.U.card + (A.V O).card)

theorem expected_mark {t : ℕ} (ht : A.r+t < m) {T : Finset (Point m)}
    (hT : T ⊆ A.U) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    A.checks t + ∑ x ∈ T, iid p (A.markF t x) ≤ A.n + A.support p := by
  have he : ∀ (c : ℝ) (W : Finset (Point m)) (g : Point m → Finset (Point m) → ℝ),
      c + ∑ x ∈ W, iid p (g x) = iid p (fun O => c + ∑ x ∈ W, g x O) := by
    intro c W g
    unfold iid
    simp only [mul_add,mul_sum,sum_add_distrib,← sum_mul,mass_sum,one_mul]
    rw [sum_comm]
  unfold support
  rw [he,he]
  exact sum_le_sum fun O _ => mul_le_mul_of_nonneg_left (A.point_mark ht hT O)
    (mass_nonneg hp.1 hp.2 O)

end Piece
end
end RM.Coarse
