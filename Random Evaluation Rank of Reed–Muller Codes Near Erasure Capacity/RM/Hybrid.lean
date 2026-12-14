import RM.NoiseBound

/-! A rank comparison by replacing one site at a time. This uses
only the single-site and two-site changes of the averaged objective. -/
namespace RM.Noise
open Finset Support
noncomputable section
variable {E : Type} [DecidableEq E]

structure Test (J : Finset E) (q : ℝ) (H : Finset E → ℝ) : Prop where
  step : ∀ j ∈ J, ∀ U ⊆ J, j ∉ U → H (insert j U) - H U ∈ Set.Icc (0:ℝ) 1
  mixed : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → ∀ U ⊆ J, j ∉ U → k ∉ U →
    (H (insert j U) - H U) - (H (insert j (insert k U)) - H (insert k U)) ≤ q

variable {S J : Finset E} {F : E → Finset E → ℝ} {H : Finset E → ℝ} {a p u t q c : ℝ}

private theorem mix_le {x y z : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (hx : x ≤ z) (hy : y ≤ z) :
    (1-c)*x+c*y ≤ z := by
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hc.2),mul_le_mul_of_nonneg_left hy hc.1]

def mix (H : Finset E → ℝ) (c : ℝ) (j : E) (U : Finset E) :=
  (1-c)*H U + c*H (insert j U)

theorem Test.reduce {j : E} (h : Test (insert j J) q H) (hj : j ∉ J)
    (hc : c ∈ Set.Icc (0:ℝ) 1) : Test J q (mix H c j) := by
  constructor
  · intro l hl U hU hne
    have hl' : l ≠ j := by rintro rfl; contradiction
    have h₀ := h.step l (mem_insert_of_mem hl) U (hU.trans (subset_insert _ _)) hne
    have h₁ := h.step l (mem_insert_of_mem hl) (insert j U)
      (insert_subset_insert _ hU) (by simp [hl',hne])
    unfold mix
    rw [insert_comm j l]
    refine ⟨?_,?_⟩
    · linarith only [mul_nonneg (sub_nonneg.mpr hc.2) h₀.1,mul_nonneg hc.1 h₁.1]
    · linarith only [mix_le hc h₀.2 h₁.2]
  · intro l hl k hk hne U hU hlU hkU
    have hl' : l ≠ j := by rintro rfl; contradiction
    have hk' : k ≠ j := by rintro rfl; contradiction
    have hh := h.mixed l (mem_insert_of_mem hl) k (mem_insert_of_mem hk) hne
    have h₀ := hh U (hU.trans (subset_insert _ _)) hlU hkU
    have h₁ := hh (insert j U) (insert_subset_insert _ hU)
      (by simp [hl',hlU]) (by simp [hk',hkU])
    unfold mix
    simp only [insert_comm j l,insert_comm j k]
    linarith only [mix_le hc h₀ h₁]

def selected (J : Finset E) (F : E → Finset E → ℝ) (O : Finset E) :=
  J.filter fun j => F j O = 1

theorem Flags.subset (h : Flags S F) (J : Finset E) {U V : Finset E} (hu : U ⊆ V) :
    selected J F U ⊆ selected J F V := by
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  have hh := h.mono j hu
  exact mem_filter.mpr ⟨hj,(h.binary j V).resolve_left (by intro hn; linarith)⟩

theorem Flags.count (h : Flags S F) (J : Finset E) (U : Finset E) :
    ((selected J F U).card:ℝ) = ∑ j ∈ J, F j U := by
  rw [selected,← sum_boole]
  exact sum_congr rfl fun j _ => by rcases h.binary j U with hh|hh <;> simp [hh]

theorem Flags.card_change (h : Flags S F) (hJ : J ⊆ S) (O : Finset E) (k : E) :
    ((selected J F (insert k O)).card:ℝ) - (selected J F (O.erase k)).card ≤
      massChange S F k O := by
  rw [h.count,h.count,← sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ => h.diff_nonneg j k O)

theorem Test.change {j : E} (h : Test (insert j J) q H) (hj : j ∉ J)
    {U V : Finset E} (hu : U ⊆ V) (hv : V ⊆ J) :
    (H U - H (insert j U)) - (H V - H (insert j V)) ≥ -q * ((V.card:ℝ) - U.card) := by
  have he (D : Finset E) (hd : D ⊆ V \ U) :
      (H U - H (insert j U)) - (H (D ∪ U) - H (insert j (D ∪ U))) ≥ -q * D.card := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert k D hk ih =>
      have hk' := mem_sdiff.mp (hd (mem_insert_self _ _))
      have hD := (subset_insert k D).trans hd
      have ha : D ∪ U ⊆ J := (union_subset (hD.trans sdiff_subset) hu).trans hv
      have hh := h.mixed j (mem_insert_self _ _) k (mem_insert_of_mem (hv hk'.1))
        (by rintro rfl; exact hj (hv hk'.1)) _ (ha.trans (subset_insert _ _))
        (notMem_mono ha hj) (by simp [hk,hk'.2])
      rw [insert_union,card_insert_of_notMem hk,Nat.cast_add,Nat.cast_one]
      linarith only [hh,ih hD]
  have hs := he _ (Subset.refl _)
  rw [sdiff_union_of_subset hu,card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at hs
  exact hs

/-- The measured mask determines every dependent flag. The other mask
has the honest product law at the common marginal c. -/
theorem Test.telescoping (h : Test J q H) (hJ : J ⊆ S) (hf : Flags S F)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hq : 0 ≤ q) :
    ∃ G : E → Finset E → ℝ, (∀ j ∈ J, ∀ O, |G j O| ≤ 1) ∧
      (∀ j ∈ J, ∀ k O, diff (G j) k O ≤ q * massChange S F k O) ∧
      ∀ O, avg J c H - H (selected J F O) = ∑ j ∈ J, (F j O - c) * G j O := by
  induction J using Finset.induction_on generalizing H with
  | empty => exact ⟨fun _ _ => 0,by simp [selected]⟩
  | @insert j J hj ih =>
    have hJ' := (subset_insert j J).trans hJ
    obtain ⟨G,hg,hd,he⟩ := ih (h.reduce hj hc) hJ'
    let f := fun O => H (selected J F O) - H (insert j (selected J F O))
    let g := fun k => if k = j then f else G k
    refine ⟨g,?_,?_,?_⟩
    · intro l hl O
      rcases mem_insert.mp hl with rfl|hl
      · have ha : selected J F O ⊆ J := filter_subset _ _
        have hh := h.step _ (mem_insert_self _ _) _ (ha.trans (subset_insert _ _)) (notMem_mono ha hj)
        simp only [g,if_true,f]
        exact abs_le.mpr ⟨by linarith only [hh.2],by linarith only [hh.1]⟩
      · simpa only [g,if_neg (show l ≠ j from fun he => hj (he ▸ hl))] using hg l hl O
    · intro l hl k O
      rcases mem_insert.mp hl with rfl|hl
      · have hh := h.change hj (hf.subset J ((erase_subset k O).trans (subset_insert k O)))
          (filter_subset _ _)
        simp only [g,if_true,diff,f]
        linarith only [hh,mul_le_mul_of_nonneg_left (hf.card_change hJ' O k) hq]
      · simpa only [g,if_neg (show l ≠ j from fun he => hj (he ▸ hl))] using hd l hl k O
    · intro O
      have hh : avg J c (mix H c j) = avg (insert j J) c H := by
        rw [avg_insert hj]
        simp only [avg,mix,mul_add,sum_add_distrib,mul_sum]
        congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      have hsum : (∑ k ∈ J, (F k O-c)*g k O) = ∑ k ∈ J, (F k O-c)*G k O := by
        apply sum_congr rfl
        intro k hk
        simp [g,show k ≠ j from fun he => hj (he ▸ hk)]
      rw [sum_insert hj,hsum,← he,hh]
      simp only [g,if_true,f,mix,selected,filter_insert]
      rcases hf.binary j O with hn|hn
      · simp only [hn,zero_ne_one,if_false]
        ring
      · simp only [hn,if_true]
        ring

theorem Test.comparison (h : Test J q H) (hJ : J ⊆ S) (hf : Flags S F)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hm : ∀ j ∈ J, avg S p (F j) = c)
    (ha : 0 < a) (hap : a ≤ p) (haq : a ≤ 1-p)
    {B : ℝ} (hB : 0 < B) (hq : 0 ≤ q) (hbq : B^3*q ≤ 1) :
    avg J c H ≤ avg S p (fun O => H (selected J F O)) +
      4/(a*B)*avg S p (total S F) := by
  obtain ⟨G,hg,hd,he⟩ := h.telescoping hJ hf hc hq
  have hh := hf.covariance_bound hJ ha hap haq hB hq hbq hg hd
  rw [← sub_le_iff_le_add']
  refine le_trans (le_of_eq ?_) hh
  have hsub (x y : Finset E → ℝ) : avg S p (fun O => x O-y O) = avg S p x - avg S p y :=
    by simp only [avg,mul_sub,sum_sub_distrib]
  calc
    _ = avg S p (fun O => avg J c H - H (selected J F O)) := by rw [hsub,Mask.total]
    _ = _ := by
      simp only [he]
      rw [avg_sum S p J (fun j O => (F j O-c)*G j O)]
      apply sum_congr rfl
      intro j hj
      simp only [hm j hj,sub_mul,hsub,avg_mul]

end
end RM.Noise
