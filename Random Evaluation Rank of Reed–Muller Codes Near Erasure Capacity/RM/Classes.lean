import RM.NoiseBound
import RM.ContactMax

/-! Equivalence classes of active dependency coordinates, derived
directly from the rank axioms in the current orientation. -/
namespace RM.History
open Finset Support Noise Dependency
noncomputable section
variable {m r : ℕ} (a : Plan m r) (i : ℕ)

theorem Plan.flag_mono (j : Point m) : Monotone (flag a i j) := by
  intro O P h
  have hh := a.spanned_mono i j h
  by_cases hj : j ∈ O
  · have hj' := h hj
    simp only [Plan.spanned,insert_erase hj,insert_erase hj',flag,
      Plan.dependencies,mem_filter,hj,hj',true_and] at hh ⊢
    simpa only [eq_comm] using hh
  · simp only [flag, Plan.dependencies,mem_filter,hj,false_and,if_false]
    split <;> norm_num

def Plan.link (O : Finset (Point m)) (j k : Point m) : Prop :=
  j ∈ O ∧ k ∈ O ∧ a.orientedRank i (O.erase j) = a.orientedRank i O ∧
  a.orientedRank i (O.erase k) = a.orientedRank i O ∧
  (j = k ∨ a.orientedRank i ((O.erase k).erase j) < a.orientedRank i O)

variable {a i} {O : Finset (Point m)} {j k l : Point m}

theorem Plan.link.symm (h : a.link i O j k) : a.link i O k j := by
  refine ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,?_⟩
  rw [erase_right_comm,eq_comm (a:=k)]
  exact h.2.2.2.2

private theorem drop_one (a : Plan m r) (i : ℕ) (O : Finset (Point m)) (j : Point m) :
    a.orientedRank i O ≤ a.orientedRank i (O.erase j) + 1 := by
  have hs := a.oriented_submod i (O.erase j) {j}
  have hm := a.oriented_mono i (show O ⊆ O.erase j ∪ {j} by
    intro k hk
    by_cases h : k = j <;> simp [h,hk])
  have hu := a.rank_single i j
  omega

theorem Plan.link.trans (h : a.link i O j k) (g : a.link i O k l) :
    a.link i O j l := by
  by_cases he : j = l
  · exact ⟨h.1,g.2.1,h.2.2.1,g.2.2.2.1,Or.inl he⟩
  rcases h.2.2.2.2 with rfl|hh
  · exact g
  rcases g.2.2.2.2 with rfl|gg
  · exact h
  refine ⟨h.1,g.2.1,h.2.2.1,g.2.2.2.1,Or.inr ?_⟩
  rw [erase_right_comm] at gg
  have hs := a.oriented_submod i ((O.erase k).erase j) ((O.erase k).erase l)
  have h₁ : (O.erase k).erase j ∪ (O.erase k).erase l = O.erase k := by
    ext x
    by_cases hx : x = j
    · simp [hx,he]
    · simp only [mem_union,mem_erase]
      tauto
  have h₂ : (O.erase k).erase j ∩ (O.erase k).erase l = ((O.erase l).erase j).erase k := by
    ext x
    simp only [mem_inter,mem_erase]
    tauto
  rw [h₁,h₂,h.2.2.2.1] at hs
  have hd := drop_one a i ((O.erase l).erase j) k
  omega

theorem Plan.hit_one (a : Plan m r) (i : ℕ) (O : Finset (Point m)) (j k : Point m) :
    hit (flag a i j) k O = 1 ↔ a.link i O j k := by
  by_cases hk : k ∈ O
  · simp only [hit,bit,if_true,one_mul,diff,insert_eq_of_mem hk,
      flag,Plan.dependencies,mem_filter,mem_erase,Plan.link,hk]
    by_cases hj : j ∈ O
    · by_cases he : j = k
      · subst j
        simp only [hk,ne_eq,not_true_eq_false,false_and,true_and,true_or,and_true]
        split <;> simp_all
      · have hv := a.oriented_mono i (erase_subset k O)
        have hw := a.oriented_mono i (erase_subset j (O.erase k))
        have hu := a.oriented_mono i (erase_subset k (O.erase j))
        rw [erase_right_comm] at hu
        have hd := drop_one a i (O.erase j) k
        rw [erase_right_comm] at hd
        simp only [he,hj,ne_eq,not_false_eq_true,true_and,false_or]
        split_ifs <;> norm_num <;> omega
    · simp [hj]
  · simp [hit,bit,hk,Plan.link]

private theorem eq_hit {w : Point m} (h : hit (flag a i j) k O = 1 ↔ hit (flag a i l) w O = 1) :
    hit (flag a i j) k O = hit (flag a i l) w O := by
  have hb (x k : Point m) : hit (flag a i x) k O = 0 ∨ hit (flag a i x) k O = 1 := by
    have hh := a.flag_mono i x ((erase_subset k O).trans (subset_insert k O))
    unfold hit bit diff flag
    unfold flag at hh
    split_ifs at * <;> norm_num at *
  rcases hb j k with hj|hj <;> rcases hb l w with hl|hl <;> simp_all

theorem Plan.flags (a : Plan m r) (i : ℕ) : Flags (a.live i) (flag a i) := by
  refine ⟨fun j O => ?_, a.flag_mono i, ?_, ?_⟩
  · unfold flag; split <;> simp
  · intro O j k
    apply eq_hit
    rw [a.hit_one,a.hit_one]
    exact ⟨fun h => h.symm,fun h => h.symm⟩
  · intro O j k hj
    have hh := (a.hit_one i O j k).mp hj
    apply sum_congr rfl
    intro l _
    apply eq_hit
    rw [a.hit_one,a.hit_one]
    exact ⟨fun h => hh.symm.trans h,fun h => hh.trans h⟩

theorem Plan.flag_mean (a : Plan m r) (i : ℕ) {j : Point m} (hj : j ∈ a.live i) (p : ℝ) :
    avg (a.live i) p (flag a i j) = p * a.site i p j := by
  let f := fun O => if a.orientedRank i (insert j O) = a.orientedRank i O
       then (1:ℝ) else 0
  have he : flag a i j = fun O => if j ∈ O then f (O.erase j) else 0 := by
    funext O
    by_cases h : j ∈ O
    · simp only [flag, Plan.dependencies, mem_filter, h, true_and, if_true, f, insert_erase h]
      simp only [eq_comm (a:=a.orientedRank i (O.erase j))]
    · simp [flag, Plan.dependencies, h]
  rw [he,Mask.present _ j hj]
  rfl

theorem Plan.total_eq (a : Plan m r) (i : ℕ) (hi : i ≤ a.h) (p : ℝ) :
    avg (a.live i) p (total (a.live i) (flag a i)) =
    p * ((a.live i).card * (deriv (a.now i).red p + p * deriv (deriv (a.now i).red) p)) := by
  let S := a.live i
  let F := flag a i
  let g := fun q => ∑ j ∈ S, avg S q (F j)
  have he : g = fun q => (S.card:ℝ)*(q*deriv (a.now i).red q) := by
    funext q
    unfold g
    rw [sum_congr rfl (fun j hj => a.flag_mean i hj q),(a.red_deriv i hi q).deriv,← mul_sum]
    change _ = (S.card:ℝ)*(q*((∑ j ∈ S, a.site i q j) / S.card))
    have hs : 0 < (S.card:ℝ) := a.live_pos i hi
    field_simp
    rfl
  have hd : HasDerivAt g (∑ j ∈ S, ∑ k ∈ S, avg S p (diff (F j) k)) p := by
    have hh (f : Finset (Point m) → ℝ) (k : Point m) : diff f k = Contact.influence f k := by
      funext O
      by_cases hk : k ∈ O
      · simp [diff,Contact.influence,insert_erase hk,insert_eq_of_mem hk]
      · simp [diff,Contact.influence,erase_eq_of_notMem hk]
    simp only [hh]
    exact HasDerivAt.fun_sum fun j _ => Contact.russo S p (F j)
  have hd' : HasDerivAt g ((S.card:ℝ)*(deriv (a.now i).red p +
      p*deriv (deriv (a.now i).red) p)) p := by
    rw [he]
    simpa only [one_mul,id_eq,Pi.mul_apply] using
      (((hasDerivAt_id p).mul (a.red_twice i hi p).hasDerivAt).const_mul (S.card:ℝ))
  rw [← hd.unique hd']
  unfold total
  rw [avg_sum S p S (fun j => cost S (F j)),mul_sum]
  apply sum_congr rfl
  intro j _
  unfold cost
  rw [avg_sum S p S (hit (F j)),mul_sum]
  exact sum_congr rfl fun k hk => hit_avg hk p (F j)

end
end RM.History
