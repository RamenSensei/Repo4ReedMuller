import RM.Contract

/-!
For each received word we count the actual compatible messages. Under a
uniform message prior, conditional loss is the ratio of two finite event
probabilities. The optimal decoder below takes only received symbols as
input. It never uses the transmitted message as side information.
-/
namespace RM.Posterior
open Finset
noncomputable section

variable {m r : ℕ}

/-- The fiber of the received symbols, described directly by evaluations. -/
def compatible (a : Message m r) (O : Finset (Point m)) : Finset (Message m r) := by
  classical
  exact univ.filter (fun b => ∀ x ∈ O, eval b x = eval a x)

theorem mem_compatible {a b : Message m r} {O : Finset (Point m)} :
    b ∈ compatible a O ↔ test r O b = test r O a := by
  classical
  simp only [compatible, mem_filter, mem_univ, true_and]
  exact ⟨fun h => funext fun x => h x.val x.property, fun h x hx => congrFun h ⟨x,hx⟩⟩

theorem self_compatible (a : Message m r) (O : Finset (Point m)) :
    a ∈ compatible a O := mem_compatible.mpr rfl

/-- Translation by a is a bijection from the true kernel to this fiber. -/
def fiberEquiv (a : Message m r) (O : Finset (Point m)) :
    LinearMap.ker (test r O) ≃ ↥(compatible a O) where
  toFun := fun u => ⟨u.val + a, mem_compatible.mpr (by
    rw [map_add, LinearMap.mem_ker.mp u.property, zero_add])⟩
  invFun := fun b => ⟨b.val - a, LinearMap.mem_ker.mpr (by
    rw [map_sub, mem_compatible.mp b.property, sub_self])⟩
  left_inv := fun u => Subtype.ext (add_sub_cancel_right u.val a)
  right_inv := fun b => Subtype.ext (sub_add_cancel b.val a)

theorem compatible_card (a : Message m r) (O : Finset (Point m)) :
    (compatible a O).card = 2 ^ defect r O := by
  let e := (fiberEquiv a O).symm.trans
    (Module.finBasis Bit (LinearMap.ker (test r O))).equivFun.toEquiv
  rw [← Fintype.card_coe (compatible a O), Fintype.card_congr e,
    Fintype.card_fun, Fintype.card_fin]
  unfold Bit
  rw [ZMod.card]
  rfl

theorem collision_iff (a : Message m r) (O : Finset (Point m)) :
    1 < (compatible a O).card ↔ bad m r O := by
  rw [compatible_card]
  unfold bad
  constructor
  · intro h
    by_contra ht
    rw [Nat.eq_zero_of_not_pos ht, pow_zero] at h
    exact (lt_irrefl _) h
  · exact fun h => Nat.one_lt_pow h.ne' (by decide)

/-- Uniform probability on the full message space. -/
def prior (S : Finset (Message m r)) : ℝ :=
  (S.card : ℝ) / Fintype.card (Message m r)

/-- Probability of a wrong guess conditioned on receiving the indicated
symbols. The numerator restricts to compatible messages other than b. -/
def conditionalError (a : Message m r) (O : Finset (Point m)) (b : Message m r) : ℝ :=
  prior ((compatible a O).erase b) / prior (compatible a O)

theorem prior_positive (a : Message m r) (O : Finset (Point m)) :
    0 < prior (compatible a O) := by
  have hc : 0 < (compatible a O).card := card_pos.mpr ⟨a,self_compatible a O⟩
  have hn : 0 < Fintype.card (Message m r) := Fintype.card_pos
  unfold prior
  positivity

theorem conditional_count (a : Message m r) (O : Finset (Point m)) (b : Message m r) :
    conditionalError a O b = (((compatible a O).erase b).card : ℝ) / (compatible a O).card := by
  have hn : 0 < (Fintype.card (Message m r) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  unfold conditionalError prior
  exact div_div_div_cancel_right₀ hn.ne' _ _

theorem error_of_member {a b : Message m r} {O : Finset (Point m)}
    (hb : b ∈ compatible a O) :
    conditionalError a O b = 1 - 1 / ((compatible a O).card : ℝ) := by
  have hc : 0 < (compatible a O).card := card_pos.mpr ⟨b,hb⟩
  rw [conditional_count, card_erase_of_mem hb, Nat.cast_sub hc, Nat.cast_one, sub_div,
    div_self (Nat.cast_pos.mpr hc).ne']

theorem error_of_nonmember {a b : Message m r} {O : Finset (Point m)}
    (hb : b ∉ compatible a O) : conditionalError a O b = 1 := by
  unfold conditionalError
  rw [erase_eq_of_notMem hb, div_self (prior_positive a O).ne']

/-- The MAP risk as a function of the mask alone. -/
def risk (m r : ℕ) (O : Finset (Point m)) : ℝ :=
  1 - 1 / ((2:ℝ) ^ defect r O)

theorem error_eq_risk {a b : Message m r} {O : Finset (Point m)}
    (hb : b ∈ compatible a O) :
    conditionalError a O b = risk m r O := by
  rw [error_of_member hb, compatible_card, Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem risk_isLeast (a : Message m r) (O : Finset (Point m)) :
    IsLeast (Set.range (conditionalError a O)) (risk m r O) := by
  refine ⟨⟨a, error_eq_risk (self_compatible a O)⟩, ?_⟩
  rintro _ ⟨b,rfl⟩
  by_cases hb : b ∈ compatible a O
  · exact (error_eq_risk hb).ge
  · rw [error_of_nonmember hb]
    exact sub_le_self _ (by positivity)

/-- A deterministic rule selecting any compatible message. The zero fallback
is used only on inconsistent inputs and is unreachable on the erasure channel. -/
def decode (r : ℕ) (O : Finset (Point m)) (y : ↥O → Bit) : Message m r := by
  classical
  exact if h : ∃ b, test r O b = y then Classical.choose h else 0

theorem decode_compatible (a : Message m r) (O : Finset (Point m)) :
    decode r O (test r O a) ∈ compatible a O := by
  classical
  have he : ∃ b, test r O b = test r O a := ⟨a,rfl⟩
  apply mem_compatible.mpr
  rw [decode, dif_pos he]
  exact Classical.choose_spec he

theorem decode_optimal (a : Message m r) (O : Finset (Point m)) :
    conditionalError a O (decode r O (test r O a)) = risk m r O ∧
    ∀ b : Message m r, risk m r O ≤ conditionalError a O b :=
  ⟨error_eq_risk (decode_compatible a O), fun b => (risk_isLeast a O).2 ⟨b,rfl⟩⟩

theorem risk_bounds (m r : ℕ) (O : Finset (Point m)) :
    fail m r O / 2 ≤ risk m r O ∧ risk m r O ≤ fail m r O := by
  by_cases hd : 0 < defect r O
  · have hf : fail m r O = 1 := by simp [fail, indicatorOf, bad, hd]
    have hn : (2:ℝ) ≤ 2 ^ defect r O := by
      exact_mod_cast (show 2 ≤ 2 ^ defect r O from Nat.one_lt_pow hd.ne' (by decide))
    have hu : 1 / ((2:ℝ) ^ defect r O) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    rw [hf]
    unfold risk
    exact ⟨by linarith only [hu], sub_le_self _ (by positivity)⟩
  · simp [fail, indicatorOf, bad, risk, Nat.eq_zero_of_not_pos hd]

theorem conditional_bounds {a b : Message m r} {O : Finset (Point m)}
    (hb : b ∈ compatible a O) :
    fail m r O / 2 ≤ conditionalError a O b ∧ conditionalError a O b ≤ fail m r O := by
  rw [error_eq_risk hb]
  exact risk_bounds m r O

/-- This comparison is valid for any nonnegative mask weights. -/
theorem weighted (m r : ℕ) (S : Finset (Finset (Point m))) (w : Finset (Point m) → ℝ)
    (hw : ∀ O, 0 ≤ w O) :
    (∑ O ∈ S, w O * receivedCollision m r O) / 2 ≤ ∑ O ∈ S, w O * risk m r O ∧
    (∑ O ∈ S, w O * risk m r O) ≤ ∑ O ∈ S, w O * receivedCollision m r O := by
  rw [collision_eq]
  constructor
  · rw [div_eq_mul_inv, sum_mul]
    refine sum_le_sum fun O _ => ?_
    rw [mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (risk_bounds m r O).1 (hw O)
  · exact sum_le_sum fun O _ => mul_le_mul_of_nonneg_left (risk_bounds m r O).2 (hw O)

theorem iid_bounds (m r : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    iid p (fail m r) / 2 ≤ iid p (risk m r) ∧ iid p (risk m r) ≤ iid p (fail m r) := by
  simpa only [iid, collision_eq] using weighted m r univ (mass p) (mass_nonneg hp hp')

theorem fixed_bounds (m r k : ℕ) :
    fixed k (fail m r) / 2 ≤ fixed k (risk m r) ∧ fixed k (risk m r) ≤ fixed k (fail m r) := by
  have h := weighted m r ((univ : Finset (Point m)).powersetCard k)
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul, collision_eq] at h
  unfold fixed
  rw [div_right_comm _ _ 2]
  exact ⟨div_le_div_of_nonneg_right h.1 (by positivity),
    div_le_div_of_nonneg_right h.2 (by positivity)⟩

/-- Transfer to the MAP block error under the sampling laws in the paper.
The theorem explicitly takes the four claims for the given order as input. -/
theorem paper_risk {c : ℝ} (h : paper m r c) (hc : 0 ≤ c) :
    (∀ p : ℝ, rate m r + gapSize m c ≤ p → p ≤ 1 → iid p (risk m r) ≤ errorBound m) ∧
    (∀ k : ℕ, K m r + ⌈(N m : ℝ) * gapSize m c⌉₊ ≤ k → k ≤ N m →
      fixed k (risk m r) ≤ errorBound m) := by
  obtain ⟨_,_,hi,hf⟩ := (paper_iff m r c).mp h
  constructor
  · intro p hp hp'
    have hgap : 0 ≤ gapSize m c := by unfold gapSize; positivity
    have hp0 := (add_nonneg (rate_mem m r).1 hgap).trans hp
    exact (iid_bounds m r hp0 hp').2.trans (hi p hp hp')
  · intro k hk hk'
    exact (fixed_bounds m r k).2.trans (hf k hk hk')

end
end RM.Posterior

