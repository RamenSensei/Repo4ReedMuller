import RM.Guard
import RM.ContactTerminal

/-! A safe, eligible sequence. Its safety is inherited by every prefix
and every orientation. -/
namespace RM.History
open Finset Contact Guard Real
noncomputable section
variable {m r : ℕ}

namespace Guard

def level (m r : ℕ) := ⌊(labelBits m r:ℝ)/2 + 8/100*A m r⌋₊
def cutoffSize (m r : ℕ) := (2:ℝ)^(-(85/100:ℝ) * A m r) * M m r

theorem level_range (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    4 * depth m r ≤ A m r := by
  have hh := Nat.lt_floor_add_one (((28/1000000:ℝ)*m + 5*depth m r)/2)
  have he : (28/1000000 : ℝ) * m + 5 * depth m r - 2 ≤ labelBits m r := by
    unfold labelBits
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hh]
  have hm' : (10:ℝ)^24 ≤ m := by exact_mod_cast hm
  apply le_min
  · have hp : (0:ℝ) < m := by linarith only [hm']
    have hw := W_upper hb
    have hmul := mul_le_mul_of_nonneg_right hw (show 0 ≤ W m r by unfold W; positivity)
    rw [← sq,W_sq hb] at hmul
    apply le_of_mul_le_mul_left _ hp
    linarith only [hmul,mul_nonneg hp.le (depth_bounds hb).1]
  · linarith only [he,hm']

theorem enough (a : Plan m r) (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r)
    (i : ℕ) (hi : i < a.h) :
    (i:ℝ) < τ m r i / (1+τ m r i) * (M m r - i) := by
  have hd := D_lower m r (i+1) (Nat.succ_pos _) (hi.trans_eq a.h_eq)
  have h₀ : 0 < τ m r i := by unfold τ; positivity
  have h₁ := a.tau_le_one i hi hb
  have hh : (i:ℝ) + 1 ≤ a.h := by exact_mod_cast hi
  have h₂ : (i:ℝ) + 1 ≤ τ m r i / 4 * M m r := by
    rw [← div_le_iff₀ (M_pos _ _),← Nat.cast_succ,← D_pow m r (i+1) (Nat.succ_pos _),
      tau_eq,show (4:ℝ) = 2^(2:ℝ) by norm_num,← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h' := mul_le_mul_of_nonneg_right (δ_bounds hm hb).2
      (show 0 ≤ D m r (i+1) by linarith only [A_large hm hb,hd])
    linarith only [h',A_large hm hb,hd,level_range hm hb]
  have h₃ : τ m r i / 2 ≤ τ m r i / (1+τ m r i) :=
    div_le_div_of_nonneg_left h₀.le (by positivity) (by linarith only [h₁])
  have h₄ : M m r / 2 ≤ M m r - i := by linarith only [a.h_bound,hh]
  exact lt_of_lt_of_le (by linarith only [h₂])
    (mul_le_mul h₃ h₄ (by have := M_pos m r; positivity) (by positivity))

theorem cutoff_large (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) :
    1 ≤ (horizon m r:ℝ) ∧ (horizon m r:ℝ) ≤ cutoffSize m r := by
  have hh := (horizon_bounds hm hb).1
  refine ⟨by exact_mod_cast hh,?_⟩
  rw [cutoffSize,← div_le_iff₀ (M_pos m r), ← D_pow _ _ _ hh]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [A_large hm hb,D_lower m r _ hh le_rfl]

end Guard

namespace Plan

def past (a : Plan m r) (i : ℕ) := (range i).image a.outer

def Secure (a : Plan m r) (i : ℕ) :=
  Safe (level m r) (balance m r / 5000) (cutoffSize m r) (a.past i)

theorem past_step {a b : Plan m r} {i : ℕ} (h : a.Prefix b i) :
    b.past (i+1) = insert (b.outer i) (a.past i) := by
  have hh : a.past i = b.past i := by
    apply image_congr
    intro k hk
    unfold outer
    rw [(h k (mem_range.mp hk)).1]
  rw [hh]
  simp [past,range_add_one]

theorem Secure.order_bound {a : Plan m r} {i t : ℕ} (h : a.Secure i)
    (hm : 10^24 ≤ m) (hb : scale m ≤ balance m r) (ht : a.firstOrder i t) :
    level m r < t := by
  by_contra! hle
  have hu := Guard.cutoff_large hm hb
  have hh := h {a.outer i} (by simpa using hu.1.trans hu.2)
  have hv : 0 < dim (level m r) (a.past i ∪ {a.outer i}) := by
    obtain ⟨g,hg,hne,hg'⟩ := (a.outerLift_iff i t).mp ht.1
    apply (Pivotal.defect_iff_active _ _).mpr
    refine ⟨a.outer i,g,⟨FiberProduct.raise hg hle,?_⟩,hne⟩
    intro z hz
    by_contra hn
    apply mem_compl.mp hz
    rcases hg' z hn with he|⟨k,hk,_,he⟩
    · exact mem_union_right _ (mem_singleton.mpr he)
    · exact mem_union_left _ (mem_image.mpr ⟨k,mem_range.mpr hk,he.symm⟩)
  have hv' : (1:ℝ) ≤ dim (level m r) (a.past i ∪ {a.outer i}) := by exact_mod_cast hv
  rw [card_singleton,Nat.cast_one] at hh
  have htop : balance m r ≤ 1 := (min_le_left _ _).trans (rate_mem _ _).2
  linarith only [htop,hh,hv']

theorem Secure.prev {a : Plan m r} {i j : ℕ} (h : a.Secure i) (hj : j ≤ i) :
    a.Secure j := by
  intro Z hZ
  exact le_trans (Nat.cast_le.mpr (Guard.mono _ (union_subset_union
    (image_mono _ (range_mono hj)) (Subset.refl _)))) (h Z hZ)

theorem secure_sequence (hm : 10^24 ≤ m) (hr : r < m) (hb : scale m ≤ balance m r)
    (hs : Sparse (labelBits m r) (level m r) (balance m r / 5000) (cutoffSize m r)) :
    ∃ b : Plan m r, b.Secure b.h ∧ ∀ j < b.h, ∃ p, b.Candidate j p := by
  obtain ⟨a⟩ := start_plan hm hb
  have ha : 0 < balance m r := (Real.rpow_pos_of_pos (N_pos_cast _) _).trans_le hb
  have htop : balance m r ≤ 1 := (min_le_left _ _).trans (rate_mem _ _).2
  have hc : 0 < balance m r / 5000 := by positivity
  obtain ⟨hu₁,hu₂⟩ := Guard.cutoff_large hm hb
  have hu := hu₁.trans hu₂
  have he (i : ℕ) (hi : i ≤ horizon m r) :
      ∃ b : Plan m r, b.Secure i ∧ ∀ j < i, ∃ p, b.Candidate j p := by
    induction i with
    | zero =>
      refine ⟨a,?_,by simp⟩
      simpa only [Secure,past,range_zero,image_empty] using hs.start hc (zero_le_one.trans hu)
    | succ i ih =>
      obtain ⟨b,hb',hprev⟩ := ih (Nat.le_of_succ_le hi)
      have hib : i < b.h := by rwa [b.h_eq]
      have hd : (b.past i).card ≤ i := card_image_le.trans (card_range _).le
      have hd' : ((b.past i).card:ℝ) ≤ cutoffSize m r :=
        (Nat.cast_le.mpr (hd.trans (Nat.le_of_succ_le hi))).trans hu₂
      obtain ⟨W,hw,hsafe⟩ := Guard.Safe.avoid hb' hs hc (by linarith only [htop]) hu hd'
      let B := W.image (fun z => z.image (Fin.castLE b.bits))
      have hcB : (B.card:ℝ) ≤ i := Nat.cast_le.mpr (card_image_le.trans (hw.trans hd))
      obtain ⟨d,p,hbd,hout,hcan⟩ := b.choose_avoiding i hib (b.width_pos i hib.le hm hr hb)
        B (hcB.trans_lt (Guard.enough b hm hb i hib))
      have hx : d.outer i ∉ W := by
        intro hx
        have hid : (d.outer i).image (Fin.castLE b.bits) = d.target i := by
          exact (label_front b.bits (d.target i)).symm.trans (d.canonical i (by rw [d.h_eq]; exact hi))
        exact hout (mem_image.mpr ⟨_,hx,hid⟩)
      refine ⟨d,?_,?_⟩
      · rw [Secure,past_step hbd]
        exact hsafe _ hx
      · intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
        · obtain ⟨q,hq⟩ := hprev j hj'
          exact ⟨q,hbd.candidate hj' hq⟩
        · exact ⟨p,hcan⟩
  obtain ⟨b,h₁,h₂⟩ := he (horizon m r) le_rfl
  exact ⟨b,by rwa [b.h_eq],by rwa [b.h_eq]⟩

end Plan
end
end RM.History
