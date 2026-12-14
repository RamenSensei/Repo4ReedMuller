import RM.Unconditional
import RM.Posterior
import RM.TransitiveExterior
open Finset
noncomputable section
namespace RM.ExternalAudit

abbrev X (m : ℕ) := Finset (Fin m)
abbrev A (m r : ℕ) := {I : X m // Finset.card I ≤ r} → ZMod 2

def ev {m r : ℕ} (a : A m r) (x : X m) :=
  ∑ I : {I : X m // Finset.card I ≤ r}, if Subtype.val I ⊆ x then a I else 0

def mat {m : ℕ} (r : ℕ) (S : Finset (X m)) : A m r →ₗ[ZMod 2] (↥S → ZMod 2) where
  toFun := fun a x => ev a (Subtype.val x)
  map_add' := by
    intro a b
    funext x
    simp only [ev, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' := by
    intro c a
    funext x
    simp only [ev, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp

def lost {m : ℕ} (r : ℕ) (S : Finset (X m)) : ℝ := by
  classical
  exact if ∃ a b : A m r, a ≠ b ∧ ∀ x ∈ S, ev a x = ev b x then 1 else 0

def goal : Prop :=
  ∀ c : ℝ, 0 < c → ∃ t : ℕ, ∀ m : ℕ, t ≤ m → ∀ r : ℕ, r ≤ m →
  let n : ℕ := 2 ^ m
  let k := ∑ j ∈ Finset.range (r+1), Nat.choose m j
  let R := (k:ℝ) / (n:ℝ)
  let ε := c * (n:ℝ) ^ (-((1:ℝ)/50000))
  let D := fun S : Finset (X m) =>
    ((k - Module.finrank (ZMod 2) (LinearMap.range (mat r S)) : ℕ) : ℝ)
  let b := (9:ℝ) * (n:ℝ)^((1:ℝ)-(21:ℝ)/1000000)
  let δ := Real.exp (-((n:ℝ)^((4973:ℝ)/10000)))
  let L := fun j => Finset.powersetCard j (Finset.univ : Finset (X m))
  let w := fun (p : ℝ) (S : Finset (X m)) =>
    p ^ (Finset.card S) * ((1:ℝ)-p) ^ (n-Finset.card S)
  (∑ S, w R S * D S) ≤ b ∧
  (∑ S ∈ L k, D S) / (Nat.choose n k:ℝ) ≤ b ∧
  (∀ p : ℝ, R+ε ≤ p → p ≤ 1 → (∑ S, w p S * lost r S) ≤ δ) ∧
  (∀ j : ℕ, k + Nat.ceil ((n:ℝ)*ε) ≤ j → j ≤ n →
    (∑ S ∈ L j, lost r S) / (Nat.choose n j:ℝ) ≤ δ)

theorem square {m : ℕ} (hm : 10^(24:ℕ) ≤ m) (r : ℕ) :
    let n : ℕ := 2^m
    let k := ∑ j ∈ Finset.range (r+1), Nat.choose m j
    let R := (k:ℝ) / (n:ℝ)
    (∑ S : Finset (X m), R^(Finset.card S) * ((1:ℝ)-R)^(n-Finset.card S) *
      (Module.finrank (ZMod 2) (LinearMap.ker (mat r S)):ℝ)) ≤
      (8:ℝ) * (n:ℝ)^((1:ℝ)-(21:ℝ)/1000000) := by
  have hh := RM.square_all hm r
  unfold RM.Square RM.rate RM.iid RM.mass at hh
  rw [RM.dim_formula, RM.card_point] at hh
  exact hh

theorem equivalence : RM.UniformScaling ↔ goal := RM.uniform_iff
theorem direct : goal := RM.main_theorem
theorem indirect : goal := Iff.mp RM.uniform_iff RM.uniform_scaling
theorem image (m r : ℕ) (S : Finset (X m)) :
    RM.obsRank r S = Module.finrank (ZMod 2) (LinearMap.range (mat r S)) := rfl
theorem kernel (m r : ℕ) (S : Finset (X m)) :
    RM.defect r S = Module.finrank (ZMod 2) (LinearMap.ker (mat r S)) := rfl
theorem collision (m r : ℕ) (S : Finset (X m)) :
    RM.fail m r S = lost r S := congrFun (RM.collision_eq m r).symm S

end RM.ExternalAudit
end

open Finset
noncomputable section
namespace RM.ExternalAudit
def lack {m : ℕ} (r : ℕ) (S : Finset (Finset (Fin m))) : ℝ := by
  classical
  exact if ∃ a : ({I : Finset (Fin m) // Finset.card I ≤ r} → ZMod 2),
      a ≠ 0 ∧ ∀ x ∈ S, (∑ I, if Subtype.val I ⊆ x then a I else 0) = 0 then 1 else 0

theorem lack_eq (m r : ℕ) :
    lack (m := m) r = RM.indicatorOf (fun O : Finset (RM.Point m) =>
      ∃ a : RM.Message m r, a ≠ 0 ∧ ∀ x ∈ O, RM.eval a x = 0) := by
  classical
  funext O
  simp [lack, RM.indicatorOf, RM.eval, RM.Message, RM.Index, RM.Point, RM.Bit]

def er (m r : ℕ) (η : ℝ) :=
  ∑ S : Finset (Finset (Fin m)), η^(Finset.card S) *
    ((1:ℝ)-η)^(2^m-Finset.card S) * lack r Sᶜ

theorem erasure14 :
    ∃ t : ℕ, ∀ m : ℕ, t ≤ m → ∀ r : ℕ, r ≤ m → ∀ e η : ℝ,
      (RM.K m r:ℝ) / (RM.N m:ℝ) ≤ 1 - e → 0 ≤ η →
      η < e - (RM.N m:ℝ)^(-((1:ℝ)/50000)) →
      er m r η ≤ Real.exp (-((RM.N m:ℝ)^((4973:ℝ)/10000))) := by
  obtain ⟨t,ht⟩ := RM.conjecture14_proved
  refine ⟨t,fun m hm r hr e η he hp hg => ?_⟩
  have hh := ht m hm r hr e η he hp hg
  rw [RM.erasures, ← lack_eq] at hh
  exact hh

theorem erasure16 :
    ∃ t : ℕ, ∀ m : ℕ, t ≤ m → ∀ r : ℕ, r ≤ m → ∀ e η : ℝ,
      (RM.K m r:ℝ) / (RM.N m:ℝ) ≤ 1 - e →
      (RM.N m:ℝ)^(-((1:ℝ)/50000)) < e → e < (1:ℝ)/2 →
      0 ≤ η → η < e^(2:ℕ) →
      er m r η ≤ Real.exp (-((RM.N m:ℝ)^((4973:ℝ)/10000))) := by
  obtain ⟨t,ht⟩ := RM.conjecture16_proved
  refine ⟨t,fun m hm r hr e η he hl hu hp hg => ?_⟩
  have hh := ht m hm r hr e η he hl hu hp hg
  rw [RM.erasures, ← lack_eq] at hh
  exact hh

theorem interpolation :
    ∃ t : ℕ, ∀ m : ℕ, t ≤ m → ∀ r : ℕ, r ≤ m →
      let k := RM.K m r + Nat.ceil ((RM.N m:ℝ)^((1:ℝ)-(1:ℝ)/50000))
      k ≤ RM.N m →
      (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Finset (Fin m))), lack r S) /
        (Nat.choose (RM.N m) k : ℝ) ≤
          Real.exp (-((RM.N m:ℝ)^((4973:ℝ)/10000))) := by
  obtain ⟨t,ht⟩ := RM.remark15_proved
  refine ⟨t,fun m hm r hr hk => ?_⟩
  have hh := ht m hm r hr hk
  unfold RM.fixed at hh
  rw [RM.card_point, ← lack_eq] at hh
  exact hh
end RM.ExternalAudit
end

open RM Finset
noncomputable section
namespace RM.ExternalAudit

theorem insufficient (m r : ℕ) (S : Finset (Point m)) (h : S.card < K m r) :
    receivedCollision m r S = 1 := by
  have hh : 0 < defect r S := by
    have := rank_nullity r S
    have := rank_le_size r S
    omega
  rw [collision_eq]
  simp [fail, indicatorOf, bad, hh]

theorem extremes (m r : ℕ) : receivedCollision m r ∅ = 1 ∧ receivedCollision m r univ = 0 := by
  have hk : 0 < K m r := Fintype.card_pos_iff.mpr ⟨⟨∅, by simp⟩⟩
  have ho : 0 < defect r (∅ : Finset (Point m)) := by
    have hi := rank_nullity r (∅ : Finset (Point m))
    have hj := rank_le_size r (∅ : Finset (Point m))
    rw [card_empty] at hj
    omega
  rw [collision_eq]
  simp [fail, indicatorOf, bad, ho, full]

theorem full_rate (m r : ℕ) (h : m ≤ r) : rate m r = 1 := by
  have hk : K m r = N m := by
    unfold K Index
    rw [Fintype.card_subtype]
    have h' : ∀ I : Point m, I ∈ univ → I.card ≤ r := by
      intro I _
      have hI := card_le_univ I
      rw [Fintype.card_fin] at hI
      exact hI.trans h
    rw [filter_true_of_mem h', card_univ, card_point]
  rw [rate, hk, div_self (N_pos_cast _).ne']

theorem not_zero (m r : ℕ) : receivedCollision m r ≠ fun _ => 0 := by
  intro h
  have hh := (extremes m r).1
  rw [h] at hh
  exact zero_ne_one hh

def sameMessage (m r : ℕ) (S : Finset (Point m)) : ℝ := by
  classical
  exact if ∃ a b : Message m r, a = b ∧ ∀ x ∈ S, eval a x = eval b x then 1 else 0

theorem not_same (m r : ℕ) : receivedCollision m r ≠ sameMessage m r := by
  intro h
  have hh := (extremes m r).2
  have ht : ∃ a b : Message m r, a = b ∧ ∀ x ∈ (univ : Finset (Point m)), eval a x = eval b x :=
    ⟨0,0,rfl,fun _ _ => rfl⟩
  rw [h, sameMessage, if_pos ht] at hh
  exact one_ne_zero hh

end RM.ExternalAudit
end

open RM Real
noncomputable section
namespace RM.ExternalAudit
theorem strict_feasibility (c : ℝ) (hc : 0 < c) : ∃ t : ℕ, ∀ j : ℕ, t ≤ j →
    let m := 2*j+1
    centralCut m < balance m j ∧
    rate m j + gapSize m c < 1 ∧
    K m j + ⌈(N m:ℝ) * gapSize m c⌉₊ < N m := by
  obtain ⟨u,hu⟩ := exists_nat_gt (400000*c)
  refine ⟨max u 8000000, fun j hj => ?_⟩
  let m := 2*j+1
  have hm : (8000000:ℝ) < m := by exact_mod_cast (show 8000000 < m by unfold m; omega)
  have hc' : 400000*c ≤ m := hu.le.trans (by exact_mod_cast (show u ≤ m by unfold m; omega))
  have hs : centralCut m < balance m j := by
    change centralCut m < min (rate (2*j+1) j) (1-rate (2*j+1) j)
    rw [half_rate,show (1:ℝ)-1/2=1/2 by norm_num,min_self, centralCut,
      show (N m:ℝ)=(2:ℝ)^m by simp [N],
      ← Real.rpow_natCast_mul (by norm_num),
      show (1:ℝ)/2=(2:ℝ)^(-(1:ℝ)) by norm_num]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    linarith only [hm]
  have hg : gapSize m c < 1/4 := by
    rw [gapSize,Real.rpow_neg (N_pos_cast m).le,← div_eq_mul_inv,
      div_lt_iff₀ (Real.rpow_pos_of_pos (N_pos_cast m) _),
      show (N m:ℝ)=(2:ℝ)^m by simp [N],
      Real.rpow_def_of_pos (by positivity), Real.log_pow]
    have hl := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)
    linarith only [hl,hm,hc',Real.add_one_le_exp ((m:ℝ) * Real.log 2 * (1/50000:ℝ))]
  have hn : (4:ℝ) ≤ N m := by
    rw [show (N m:ℝ)=(2:ℝ)^m by simp [N]]
    exact (show (4:ℝ) = 2^2 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num) (show 2 ≤ m by unfold m; omega))
  have hr : rate m j = 1/2 := half_rate j
  refine ⟨hs, by change rate m j + gapSize m c < 1; linarith only [hg,hr],?_⟩
  change K m j + ⌈(N m:ℝ) * gapSize m c⌉₊ < N m
  have hk := N_mul_rate m j
  rw [hr] at hk
  have hp : 0 ≤ gapSize m c := by unfold gapSize; positivity
  have hceil := Nat.ceil_lt_add_one (mul_nonneg (N_pos_cast m).le hp)
  have h : (K m j:ℝ) + ⌈(N m:ℝ) * gapSize m c⌉₊ < N m := by
    linarith only [hk,hn,hceil,mul_lt_mul_of_pos_left hg (N_pos_cast m)]
  exact_mod_cast h
end RM.ExternalAudit
end

open RM Real
namespace RM.ExternalAudit
theorem floor_count : ∃ t : ℕ, ∀ m : ℕ, t ≤ m → ∀ r ≤ m,
    let j := K m r + Nat.floor ((N m:ℝ)^((1:ℝ)-1/50000))
    j ≤ N m → fixed j (receivedCollision m r) ≤ errorBound m := by
  obtain ⟨t,ht⟩ := uniform_scaling (1/2) (by norm_num)
  refine ⟨max t 2,fun m hm r hr hj => ?_⟩
  rw [collision_eq]
  apply (ht m (by omega) r hr).2.2.2 _ _ hj
  apply Nat.add_le_add_left
  apply Nat.ceil_le.mpr
  have hb : (2:ℝ) ≤ (N m:ℝ)^((1:ℝ)-1/50000) := by
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    rw [show (N m:ℝ)=(2:ℝ)^m by simp [N],
      ← Real.rpow_natCast_mul (by norm_num)]
    exact (Real.rpow_one 2).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hm']))
  have ht' := Nat.lt_floor_add_one ((N m:ℝ)^((1:ℝ)-1/50000))
  have he : (N m:ℝ) * gapSize m (1/2) = (N m:ℝ)^((1:ℝ)-1/50000)/2 := by
    rw [gapSize, sub_eq_add_neg, Real.rpow_add (N_pos_cast _), Real.rpow_one]
    ring
  rw [he]
  linarith only [hb,ht']
end RM.ExternalAudit
