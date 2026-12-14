import RM.ContactEligible

/-! Conditional expectations for adaptive label selection. The potential of a
forbidden set is a power of the unused budget. No independence of different
deletions is needed. -/
namespace RM.History
open Finset Signed Real
noncomputable section

namespace Contact
variable {E : Type} [DecidableEq E]

theorem power_step {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (k : ℕ) :
    x^k + k*c*x^(k-1) ≤ (x+c)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ (x+c)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (add_nonneg hx hc))
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel,Nat.cast_succ,pow_succ x k]
      linarith only [show 0 ≤ (k+1:ℝ) * c^2 * x^k by positivity]

theorem erase_sum (U G : Finset E) {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hg : 1 ≤ G.card * c) :
    ∑ z ∈ G, x^(U.erase z).card ≤ (G.card:ℝ) * (x+c)^U.card := by
  have he (z : E) : x^(U.erase z).card ≤ x^U.card +
      (if z ∈ U then x^(U.card-1) else 0) := by
    by_cases hz : z ∈ U
    · rw [if_pos hz, card_erase_of_mem hz]
      exact le_add_of_nonneg_left (pow_nonneg hx _)
    · rw [if_neg hz, erase_eq_of_notMem hz, add_zero]
  apply le_trans (sum_le_sum (fun z _ => he z))
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hh : ((G.filter fun z => z ∈ U).card : ℝ) ≤ U.card := by
    exact_mod_cast card_le_card (show G.filter (fun z => z ∈ U) ⊆ U
      from fun _ h => (mem_filter.mp h).2)
  have hl := hh.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hg)
  apply le_trans _ (mul_le_mul_of_nonneg_left (power_step hx hc _) (Nat.cast_nonneg _))
  rw [mul_add]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_right hl (pow_nonneg hx (U.card-1))).trans ?_
  exact le_of_eq (by ring)

/-- Upper bound for all forbidden completion events after deleting D. -/
def risk (S : Finset (Finset E)) (D : Finset E) (x : ℝ) :=
  ∑ W ∈ S, x^(W \ D).card

theorem avoids {S : Finset (Finset E)} {D : Finset E} {x : ℝ}
    (hx : 0 ≤ x) (h : risk S D x < 1) : ∀ W ∈ S, ¬ W ⊆ D := by
  intro W hw he
  have hh : x^(W \ D).card ≤ risk S D x :=
    single_le_sum (f:=fun T => x^(T \ D).card) (fun _ _ => pow_nonneg hx _) hw
  rw [sdiff_eq_empty_iff_subset.mpr he,card_empty,pow_zero] at hh
  exact h.not_ge hh

theorem risk_step (S : Finset (Finset E)) (D G : Finset E) {x c : ℝ}
    (hx : 0 ≤ x) (hc : 0 ≤ c) (hg : 1 ≤ G.card * c) :
    ∃ z ∈ G, risk S (insert z D) x ≤ risk S D (x+c) := by
  have hne : G.Nonempty := by
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn] at hg
    norm_num at hg
  apply exists_le_of_sum_le (g:=fun _ => risk S D (x+c)) hne
  rw [sum_const,nsmul_eq_mul]
  unfold risk
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun W _ => ?_
  simp only [sdiff_insert]
  exact erase_sum _ _ hx hc hg
end Contact

variable {m r : ℕ}

def allowance (m r i : ℕ) : ℝ := 4/(M m r * τ m r i)

theorem allowance_pos (m r i : ℕ) : 0 < allowance m r i := by
  unfold allowance M τ
  positivity

theorem depth_one (h : scale m ≤ balance m r) : 1 ≤ depth m r := by
  have hp : 0 < balance m r := (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le h
  have hh : balance m r ≤ 1/2 := by
    have h₁ : balance m r ≤ rate m r := min_le_left _ _
    have h₂ : balance m r ≤ 1-rate m r := min_le_right _ _
    linarith
  have hl := Real.log_le_log hp hh
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at hl
  rw [depth,le_div_iff₀ (Real.log_pos (by norm_num))]
  linarith only [hl]

namespace Plan

variable {i j : ℕ} {a b : Plan m r}

theorem tau_le_one (a : Plan m r) (i : ℕ) (hi : i < a.h)
    (h : scale m ≤ balance m r) : τ m r i ≤ 1 := by
  have hh : (i:ℝ)+1 ≤ a.h := by exact_mod_cast hi
  have hl : 1 ≤ M m r / ((i:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hh,a.h_bound,Nat.cast_nonneg (α:=ℝ) i]
  have hu : 0 ≤ Real.log (M m r / ((i:ℝ)+1)) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hl) (Real.log_pos (by norm_num)).le
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (depth_bounds h).1).trans (mul_nonneg (by positivity) hu))

theorem enough (a : Plan m r) (i : ℕ) (hi : i < a.h) (hb : scale m ≤ balance m r)
    {G : Finset (Point m)}
    (hg : τ m r i / (1+τ m r i) * (M m r - i) ≤ (G.card:ℝ)) :
    1 ≤ G.card * allowance m r i := by
  have ht := a.tau_le_one i hi hb
  have hm : 0 < M m r := by unfold M; positivity
  have hp : 0 < τ m r i := by unfold τ; positivity
  have hh : (i:ℝ)+1 ≤ a.h := by exact_mod_cast hi
  have hd : M m r / 2 ≤ M m r - i := by linarith only [a.h_bound,hh]
  have hl := (mul_le_mul (div_le_div_of_nonneg_left hp.le (by positivity)
    (show 1+τ m r i ≤ 2 by linarith only [ht])) hd (by positivity) (by positivity)).trans hg
  rw [allowance,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hl]

def deleted (a : Plan m r) (i : ℕ) := (range i).image a.target

theorem Prefix.deleted (h : a.Prefix b i) : a.deleted i = b.deleted i :=
  image_congr (fun _ hj => (h _ (mem_range.mp hj)).1)

theorem Prefix.next_deleted (h : a.Prefix b i) :
    b.deleted (i+1) = insert (b.target i) (a.deleted i) := by
  rw [h.deleted]
  simp only [Plan.deleted, range_add_one, image_insert]

theorem Prefix.candidate (h : a.Prefix b i) (hj : j < i) {p : ℝ} (hc : a.Candidate j p) :
    b.Candidate j p := by
  have h' := h.take hj.le
  have hr := (h j hj).2
  refine ⟨h'.maximizer hr hc.maximizer, fun hv => ?_⟩
  rw [← h'.now hr] at hv
  obtain ⟨ht,he⟩ := hc.violating hv
  exact ⟨h'.tangency hr ht, by rwa [← h.column hj, ← h'.logOdds hr]⟩


open Contact

/-- A deterministic version of adaptive selection by conditional expectations.
The initial union bound uses one term per forbidden set of deleted labels. -/
theorem sequence (a : Plan m r) (hb : scale m ≤ balance m r)
    (S : Finset (Finset (Point m))) {T : ℝ}
    (ht : ∑ j ∈ range a.h, allowance m r j ≤ T)
    (hu : ∑ W ∈ S, T^W.card < 1)
    (hw : ∀ b : Plan m r, ∀ i < b.h, (∀ W ∈ S, ¬ W ⊆ b.deleted i) →
      0 < (b.state i).width) :
    ∃ b : Plan m r, (∀ j < b.h, ∃ p, b.Candidate j p) ∧
      ∀ i ≤ b.h, ∀ W ∈ S, ¬ W ⊆ b.deleted i := by
  let R (i : ℕ) := T - ∑ j ∈ range i, allowance m r j
  have hr (i : ℕ) (hi : i ≤ a.h) : 0 ≤ R i :=
    sub_nonneg.mpr ((sum_le_sum_of_subset_of_nonneg (range_mono hi)
      (fun j _ _ => (allowance_pos m r j).le)).trans ht)
  have he (i : ℕ) (hi : i ≤ a.h) :
      ∃ b : Plan m r, (∀ j < i, ∃ p, b.Candidate j p) ∧ risk S (b.deleted i) (R i) < 1 := by
    induction i with
    | zero =>
      refine ⟨a,by simp,?_⟩
      simpa only [risk,deleted,R,range_zero,image_empty,sum_empty,sub_zero,sdiff_empty] using hu
    | succ i ih =>
      obtain ⟨b,hprev,hb'⟩ := ih (Nat.le_of_succ_le hi)
      have hd : b.h = a.h := b.h_eq.trans a.h_eq.symm
      have hib : i < b.h := hd.symm ▸ hi
      have hw' := hw b i hib (avoids (hr i (Nat.le_of_succ_le hi)) hb')
      obtain ⟨d,p,G,_,hg,hc⟩ := b.candidates i hib hw'
      have hR : R (i+1) + allowance m r i = R i := by
        unfold R
        rw [sum_range_succ]
        ring
      obtain ⟨z,hz,hz'⟩ := risk_step S (b.deleted i) G (hr _ hi)
        (allowance_pos m r i).le (b.enough i hib hb hg)
      obtain ⟨c,hbc,_,hcz,hcan⟩ := hc z hz
      refine ⟨c,?_,?_⟩
      · intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
        · obtain ⟨q,hq⟩ := hprev j hj'
          exact ⟨q,hbc.candidate hj' hq⟩
        · exact ⟨p,hcan⟩
      · rw [hbc.next_deleted,hcz]
        rw [hR] at hz'
        exact hz'.trans_lt hb'
  obtain ⟨b,hc,hs⟩ := he a.h le_rfl
  have hd : b.h = a.h := b.h_eq.trans a.h_eq.symm
  refine ⟨b,by rwa [hd],?_⟩
  rw [hd]
  intro i hi W hw' hu'
  exact avoids (hr _ le_rfl) hs W hw' (hu'.trans (image_mono _ (range_mono hi)))

end Plan
end
end RM.History
