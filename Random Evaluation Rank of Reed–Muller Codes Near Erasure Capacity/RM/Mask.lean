import RM.Support

/-! Exact changes of the ground set in Bernoulli sums. The identities
are polynomial and hold for all real p, including both endpoints. -/
namespace RM.Mask
open Finset Support
noncomputable section
variable {E : Type} [DecidableEq E]

theorem expect_map (S : Finset E) (p : ℝ) (f : Finset E → ℝ) :
    iid p (fun O : Finset S => f (O.map (Function.Embedding.subtype (· ∈ S)))) =
      avg S p f := by
  let e := Function.Embedding.subtype (· ∈ S)
  unfold avg iid
  refine sum_bij (fun O _ => O.map e) ?_ ?_ ?_ ?_
  · intro O _
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  · exact fun _ _ _ _ he => map_injective e he
  · intro O ho
    exact ⟨O.subtype (· ∈ S),mem_univ _,subtype_map_of_mem (fun _ hx => mem_powerset.mp ho hx)⟩
  · intro O _
    simp only [mass,Fintype.card_coe,card_map,e]

omit [DecidableEq E] in
theorem agree (S : Finset E) (p : ℝ) {f g : Finset E → ℝ}
    (h : ∀ O ⊆ S, f O = g O) : avg S p f = avg S p g := by
  refine sum_congr rfl fun O ho => ?_
  rw [h O (mem_powerset.mp ho)]

theorem keep (S T : Finset E) (h : T ⊆ S) (p : ℝ) (f : Finset E → ℝ) :
    avg S p (fun O => f (O ∩ T)) = avg T p f := by
  suffices hh : ∀ D ⊆ S \ T, avg (D ∪ T) p (fun O => f (O ∩ T)) = avg T p f by
    simpa only [sdiff_union_of_subset h] using hh _ (Subset.refl _)
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _
    rw [empty_union]
    apply agree
    intro O ho
    rw [inter_eq_left.mpr ho]
  | @insert j D hj ih =>
    intro hd
    have ht := (mem_sdiff.mp (hd (mem_insert_self j D))).2
    have hn : j ∉ D ∪ T := by simp [hj,ht]
    rw [insert_union,avg_insert hn]
    simp only [insert_inter_of_notMem ht]
    rw [ih ((subset_insert j D).trans hd)]
    ring

theorem complement (S : Finset E) (p : ℝ) (f : Finset E → ℝ) :
    avg S p (fun O => f (S \ O)) = avg S (1-p) f := by
  unfold avg
  refine sum_bij (fun O _ => S \ O) (fun _ _ => mem_powerset.mpr sdiff_subset) ?_ ?_ ?_
  · intro A ha B hb h
    simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha),Finset.sdiff_sdiff_eq_self (mem_powerset.mp hb)]
      using congrArg (fun T => S \ T) h
  · intro O ho
    exact ⟨S \ O, mem_powerset.mpr sdiff_subset,Finset.sdiff_sdiff_eq_self (mem_powerset.mp ho)⟩
  · intro O ho
    have hx := mem_powerset.mp ho
    rw [card_sdiff_of_subset hx, Nat.sub_sub_self (card_le_card hx), sub_sub_cancel,mul_comm (p^_)]

theorem present (S : Finset E) (j : E) (hj : j ∈ S) (p : ℝ) (f : Finset E → ℝ) :
    avg S p (fun O => if j ∈ O then f (O.erase j) else 0) =
      p * avg S p (fun O => f (O.erase j)) := by
  have he : avg (S.erase j) p (fun O => if j ∈ O then f (O.erase j) else 0) =
      avg (S.erase j) p (fun _ => 0) := by
    apply agree
    intro O ho
    exact if_neg (notMem_mono ho (notMem_erase j S))
  have hz : avg (S.erase j) p (fun _ => (0:ℝ)) = 0 := by simp [avg]
  conv_lhs => arg 1; rw [← insert_erase hj]
  conv_rhs => arg 2; arg 1; rw [← insert_erase hj]
  rw [avg_insert (notMem_erase _ _),avg_insert (notMem_erase _ _),he,hz]
  simp only [mem_insert_self,if_true,erase_insert_eq_erase]
  ring

theorem card (S : Finset E) (p : ℝ) : avg S p (fun O => (O.card:ℝ)) = S.card * p := by
  have hh := expect_map S p (fun O => (O.card:ℝ))
  simp only [card_map,iid_card,Fintype.card_coe] at hh
  exact hh.symm

theorem total (S : Finset E) (p c : ℝ) : avg S p (fun _ => c) = c := by
  rw [← expect_map]
  simp only [iid, ← sum_mul, mass_sum, one_mul]

end
end RM.Mask
