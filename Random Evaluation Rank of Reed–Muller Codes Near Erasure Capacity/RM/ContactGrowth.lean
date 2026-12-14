import RM.ContactSelect
import RM.Fiber

/-! A cumulative lower bound using the label codes in both orientations. -/
namespace RM.History
open Finset
noncomputable section

namespace Contact
theorem rate_mono (d : ℕ) {j k : ℤ} (h : j ≤ k) :
    Overlap.rate d j ≤ Overlap.rate d k := by
  apply Overlap.avg_mono (by norm_num) (by norm_num)
  intro x _
  unfold Overlap.ball
  split_ifs <;> first | norm_num; done | omega

theorem codim_lower (d j : ℕ) (D : Finset (Point d)) :
    D.card + K d j ≤ defect j Dᶜ + N d := by
  have hh := rank_nullity j Dᶜ
  have hr := rank_le_size j Dᶜ
  rw [card_compl,card_point] at hr
  have hd := card_le_univ D
  rw [card_point] at hd
  omega
end Contact

namespace Plan
variable {m r : ℕ}

def removed (a : Plan m r) (i : ℕ) (d : Bool) :=
  ((range i).filter fun j => a.rev j = d).image a.outer

def nullity (a : Plan m r) (j i : ℕ) (d : Bool) :=
  defect j (a.removed i d)ᶜ

def totalNullity (a : Plan m r) (j i : ℕ) :=
  a.nullity j i false + a.nullity j i true

theorem mem_removed (a : Plan m r) (i : ℕ) (d : Bool) (x : Point (labelBits m r)) :
    x ∈ a.removed i d ↔ ∃ k < i, a.rev k = d ∧ x = a.outer k := by
  simp only [removed,mem_image,mem_filter,mem_range]
  exact ⟨fun ⟨k,⟨hk,he⟩,hx⟩ => ⟨k,hk,he,hx.symm⟩,
    fun ⟨k,hk,he,hx⟩ => ⟨k,⟨hk,he⟩,hx.symm⟩⟩

theorem next_removed (a : Plan m r) (i : ℕ) (d : Bool) :
    a.removed (i+1) d =
      if a.rev i = d then insert (a.outer i) (a.removed i d) else a.removed i d := by
  simp only [removed,range_add_one,filter_insert]
  split <;> simp

theorem outer_inj (a : Plan m r) : Set.InjOn a.outer (Set.Iio a.h) := by
  intro i hi k hk he
  have hh : label r (a.target i) = a.target k :=
    (a.front_iff k hk (a.target i)).mp he
  exact a.injective hi hk ((a.canonical i hi).symm.trans hh)

theorem card_removed (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) :
    (a.removed i false).card + (a.removed i true).card = i := by
  have he (d : Bool) : (a.removed i d).card = ((range i).filter fun j => a.rev j = d).card :=
    card_image_of_injOn (a.outer_inj.mono fun _ h => (mem_range.mp (mem_filter.mp h).1).trans_le hi)
  rw [he,he,← card_range i]
  simp only [card_range]
  simpa only [Bool.not_eq_false, card_range] using
    card_filter_add_card_filter_not (s:=range i) (fun j => a.rev j = false)

theorem total_lower (a : Plan m r) (i j : ℕ) (hi : i ≤ a.h) :
    i + 2 * K (labelBits m r) j ≤ a.totalNullity j i + 2 * N (labelBits m r) := by
  have h₀ := Contact.codim_lower _ j (a.removed i false)
  have h₁ := Contact.codim_lower _ j (a.removed i true)
  have hc := a.card_removed i hi
  unfold totalNullity nullity
  omega

theorem active_nullity (a : Plan m r) (i j : ℕ) :
    a.totalNullity j (i+1) + a.nullity j i (a.rev i) =
      a.totalNullity j i + a.nullity j (i+1) (a.rev i) := by
  unfold totalNullity nullity
  rw [a.next_removed i false, a.next_removed i true, a.next_removed i (a.rev i)]
  cases a.rev i <;> simp <;> omega

theorem total_step (a : Plan m r) (i j : ℕ) :
    a.totalNullity j (i+1) ≤ a.totalNullity j i + 1 := by
  have h := a.active_nullity i j
  suffices hh : a.nullity j (i+1) (a.rev i) ≤ a.nullity j i (a.rev i) + 1 by omega
  unfold nullity
  rw [a.next_removed, if_pos rfl]
  let D := a.removed i (a.rev i)
  have he : (insert (a.outer i) D)ᶜ = Dᶜ.erase (a.outer i) := by
    ext x
    simp
  rw [he]
  have hc : Dᶜ.card - (Dᶜ.erase (a.outer i)).card ≤ 1 := by
    by_cases hz : a.outer i ∈ Dᶜ
    · rw [card_erase_of_mem hz]
      omega
    · rw [erase_eq_of_notMem hz]
      omega
  exact (defect_loss j (erase_subset _ _)).trans (Nat.add_le_add_left hc _)

theorem growth_lift (a : Plan m r) (i j : ℕ)
    (hg : a.totalNullity j i < a.totalNullity j (i+1)) : a.outerLift i j := by
  have h := a.active_nullity i j
  have hh : a.nullity j i (a.rev i) < a.nullity j (i+1) (a.rev i) := by omega
  by_contra hn
  apply hh.not_ge
  unfold nullity
  apply Submodule.finrank_mono
  intro g hmem
  rw [mem_test_ker] at hmem ⊢
  intro x hx
  by_contra hne
  have hp (z) (hz : eval g z ≠ 0) : a.allowed i z := by
    have hz' : z ∈ a.removed (i+1) (a.rev i) :=
      by_contra fun h' => hz (hmem z (mem_compl.mpr h'))
    rwa [a.next_removed,if_pos rfl,mem_insert,a.mem_removed] at hz'
  have he : x = a.outer i := (hp x hne).resolve_right
    (fun h' => (mem_compl.mp hx) ((a.mem_removed _ _ _).mpr h'))
  exact hn ⟨g,he ▸ hne,hp⟩

theorem loss_nonneg (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    0 ≤ a.loss i := by
  rw [a.loss_rank i hi]
  positivity

theorem loss_sum (a : Plan m r) (hr : r < m) (j : ℕ)
    {L : ℝ} (hl : 0 ≤ L)
    (h₀ : L ≤ Overlap.rate (freeBits m r) ((r:ℤ)-j))
    (h₁ : L ≤ Overlap.rate (freeBits m r) (((m-1-r:ℕ):ℤ)-j))
    (i : ℕ) (hi : i ≤ a.h) :
    a.totalNullity j i * L ≤ ∑ k ∈ range i, a.loss k := by
  induction i with
  | zero => simp [totalNullity,nullity,removed,full]
  | succ i ih =>
    rw [sum_range_succ]
    have h := ih (Nat.le_of_succ_le hi)
    rcases le_or_gt (a.totalNullity j (i+1)) (a.totalNullity j i) with h' | h'
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h') hl).trans
        (h.trans (le_add_of_nonneg_right (a.loss_nonneg i hi)))
    obtain ⟨t,ht⟩ := a.firstOrder_exists i hi
    have hle : t ≤ j := le_of_not_gt fun hlt => ht.2.1 j hlt (a.growth_lift i j h')
    have hL : L ≤ a.loss i := by
      rw [a.supported i hi hr ht,a.order_eq i t hr]
      refine le_trans ?_ (Contact.rate_mono (freeBits m r)
        (sub_le_sub_left (show (t:ℤ) ≤ j by exact_mod_cast hle) (a.baseOrder i : ℤ)))
      unfold baseOrder
      cases a.rev i
      · exact h₀
      · exact h₁
    have hc : (a.totalNullity j (i+1):ℝ) ≤ a.totalNullity j i + 1 := by
      exact_mod_cast a.total_step i j
    linarith only [h,hL,mul_le_mul_of_nonneg_right hc hl]

end Plan
end
end RM.History
