import RM.Signed
import RM.Sampling
import RM.Code

/-!
The initial profile of the conditional comparison is the actual
expected number of redundant RM observations, divided by the code length.
-/
namespace RM
open Finset
noncomputable section

def rate (m r : ℕ) : ℝ := (K m r : ℝ) / N m
def mean (m r : ℕ) : Finset (Point m) → ℝ := fun O => (defect r O : ℝ)

theorem iid_card (E : Type) [Fintype E] (p : ℝ) :
    iid p (fun O : Finset E => (O.card : ℝ)) = (Fintype.card E : ℝ) * p := by
  have h (z : ℝ) : ∑ O : Finset E, mass p O * ((O.card:ℝ)-z)^2 =
      (Fintype.card E : ℝ) * p * (1-p) + (Fintype.card E * p - z)^2 := by
    simpa only [powerset_univ, card_univ, mass] using second_moment (univ : Finset E) p z
  have hd : (∑ O : Finset E, mass p O * ((O.card : ℝ)-1)^2) =
      (∑ O : Finset E, mass p O * ((O.card : ℝ)-0)^2) -
      2 * iid p (fun O : Finset E => (O.card : ℝ)) + (∑ O : Finset E, mass p O) := by
    unfold iid
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro O _
    ring
  rw [h, h, mass_sum] at hd
  linarith only [hd]

theorem N_pos_cast (m : ℕ) : 0 < (N m : ℝ) := by
  unfold N
  positivity

theorem rate_mem (m r : ℕ) : rate m r ∈ Set.Icc (0:ℝ) 1 := by
  unfold rate
  refine ⟨by positivity, (div_le_iff₀ (N_pos_cast m)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast K_le_N m r

theorem N_mul_rate (m r : ℕ) : (N m : ℝ) * rate m r = K m r :=
  mul_div_cancel₀ _ (N_pos_cast m).ne'

def redundancy (m r : ℕ) (O : Finset (Point m)) : ℝ :=
  (O.card : ℝ) - obsRank r O

theorem mean_redundancy (m r : ℕ) (p : ℝ) :
    iid p (mean m r) - iid p (redundancy m r) = (K m r : ℝ) - (N m : ℝ) * p := by
  have hs : (K m r : ℝ) = (∑ O : Finset (Point m), mass p O * (K m r : ℝ)) := by
    rw [← sum_mul, mass_sum, one_mul]
  have hc := iid_card (Point m) p
  rw [card_point] at hc
  rw [← hc, hs]
  unfold iid
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun O _ => ?_
  have h : (obsRank r O : ℝ) + defect r O = K m r := by exact_mod_cast rank_nullity r O
  unfold mean redundancy
  rw [← h]
  ring

theorem critical_identity (m r : ℕ) :
    iid (rate m r) (mean m r) = iid (rate m r) (redundancy m r) := by
  have h := mean_redundancy m r (rate m r)
  rw [N_mul_rate, sub_self] at h
  exact sub_eq_zero.mp h

def balance (m r : ℕ) : ℝ := min (rate m r) (1 - rate m r)

/-- Trivial defect bound for arbitrary orders, including the full code. -/
theorem critical_trivial (m r : ℕ) :
    iid (rate m r) (mean m r) ≤ (N m : ℝ) * balance m r := by
  let p := rate m r
  have hp := rate_mem m r
  have hm := mass_sum (Point m) p
  have hc := iid_card (Point m) p
  rw [card_point] at hc
  change iid p (mean m r) ≤ (N m : ℝ) * min p (1-p)
  rw [mul_min_of_nonneg _ _ (N_pos_cast _).le]
  apply le_min
  · have h : (N m : ℝ) * p = ∑ O : Finset (Point m), mass p O * (K m r : ℝ) := by
      rw [← sum_mul, hm, one_mul]
      exact N_mul_rate m r
    rw [h]
    apply sum_le_sum
    intro O _
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp.1 hp.2 O)
    unfold mean
    exact_mod_cast (defect_bounds r O).1
  · have h : (N m : ℝ) * (1-p) = ∑ O : Finset (Point m), mass p O * ((N m : ℝ) - O.card) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hm, one_mul, mul_one]
      unfold iid at hc
      rw [hc]
    rw [h]
    apply sum_le_sum
    intro O _
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp.1 hp.2 O)
    unfold mean
    have hh := (defect_bounds r O).2
    have ho := card_le_univ O
    rw [card_point] at ho
    have h' : defect r O + O.card ≤ N m := by omega
    exact le_sub_iff_add_le.mpr (by exact_mod_cast h')

def depth (m r : ℕ) : ℝ := -Real.log (balance m r) / Real.log 2

def labelBits (m r : ℕ) : ℕ :=
  2 * ⌊((28/1000000 : ℝ) * m + 5 * depth m r) / 2⌋₊

def width (m r : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((92/100 : ℝ) * labelBits m r - 3 * depth m r))

def scale (m : ℕ) : ℝ := (N m : ℝ) ^ (-(21/1000000 : ℝ))

theorem width_pos (m r : ℕ) : 0 < width m r := by
  unfold width
  positivity

theorem width_le (m r : ℕ) : width m r ≤ 4 * scale m := by
  have hp := rate_mem m r
  have h0 : 0 ≤ balance m r := le_min hp.1 (sub_nonneg.mpr hp.2)
  have h1 : balance m r ≤ 1 := (min_le_left _ _).trans hp.2
  have hd : 0 ≤ depth m r :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos h0 h1)) (Real.log_pos (by norm_num)).le
  have hf := Nat.lt_floor_add_one (((28/1000000 : ℝ) * m + 5 * depth m r) / 2)
  have hb : (28/1000000 : ℝ) * m + 5 * depth m r - 2 ≤ labelBits m r := by
    unfold labelBits
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hf]
  have hpow : 4 * scale m = (2 : ℝ) ^ ((2 : ℝ) + m * (-(21/1000000 : ℝ))) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast_mul (by norm_num)]
    unfold scale N
    norm_num
  rw [hpow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith only [hb, hd, Nat.cast_nonneg (α := ℝ) m])

theorem scale_mul (m : ℕ) :
    (N m : ℝ) * scale m = (N m : ℝ) ^ (1 - 21 / 1000000 : ℝ) := by
  rw [sub_eq_add_neg, Real.rpow_add (N_pos_cast m), Real.rpow_one]
  rfl

/-! A sequence of mixed minors of the actual evaluation matrix.
A label is the restriction of a point to the first b bit positions.
All indices are zero-based. The variable `i` denotes the number of already
deleted fibers, so that turn i is step i+1 in the paper. -/
namespace History

def M (m r : ℕ) : ℝ := (2 : ℝ) ^ labelBits m r

def κ (m r : ℕ) : ℝ := balance m r / 65536

def label {m : ℕ} (r : ℕ) (u : Point m) : Point m :=
  u.filter fun j => j.val < labelBits m r

def τ (m r i : ℕ) : ℝ :=
  let D := Real.log (M m r / ((i : ℝ) + 1)) / Real.log 2
  (2:ℝ) ^ (-3 * depth m r - 400 * ((labelBits m r : ℝ) / m) * D)

def horizon (m r : ℕ) : ℕ :=
  let W := Real.sqrt ((m : ℝ) * depth m r)
  let A := min (39 / 1000 * W) (8 / 10 * labelBits m r)
  ⌊M m r * (2:ℝ) ^ (-A)⌋₊

/-- In the original orientation, `true` means shortening and `false` puncturing. -/
structure Plan (m r : ℕ) where
  h : ℕ
  h_eq : h = horizon m r
  h_pos : 0 < h
  h_bound : (h : ℝ) ≤ M m r / 2
  bits : labelBits m r ≤ m
  target : ℕ → Point m
  rev : ℕ → Bool
  canonical : ∀ i < h, label r (target i) = target i
  injective : Set.InjOn target (Set.Iio h)

variable {m r : ℕ}

def Plan.live (a : Plan m r) (i : ℕ) : Finset (Point m) :=
  univ.filter fun u => ∀ j ∈ range i, label r u ≠ a.target j

def Plan.zeros (a : Plan m r) (i : ℕ) : Finset (Point m) :=
  univ.filter fun u => ∃ j ∈ range i, a.rev j = true ∧ label r u = a.target j

/-- Rank after shortening on D. The two ranks are computed on the original code.
Only observations on surviving coordinates are passed as O. -/
def minorRank (r : ℕ) (D O : Finset (Point m)) : ℕ :=
  obsRank r (D ∪ O) - obsRank r D

/-- The rank difference exactly measures the image of the evaluation map
on messages that vanish at the shortened coordinates. -/
theorem minorRank_eq (r : ℕ) (D O : Finset (Point m)) :
    minorRank r D O = Module.finrank Bit
      (LinearMap.range ((test r O).domRestrict (LinearMap.ker (test r D)))) := by
  let f := (test r O).domRestrict (LinearMap.ker (test r D))
  have hk (a : LinearMap.ker (test r D)) :
      a ∈ LinearMap.ker f ↔ a.val ∈ LinearMap.ker (test r O) := Iff.rfl
  have hu (a : Message m r) :
      a ∈ LinearMap.ker (test r (D ∪ O)) ↔
      a ∈ LinearMap.ker (test r D) ∧ a ∈ LinearMap.ker (test r O) := by
    rw [mem_test_ker, mem_test_ker, mem_test_ker]
    constructor
    · exact fun h => ⟨fun x hx => h _ (mem_union_left _ hx), fun x hx => h _ (mem_union_right _ hx)⟩
    · exact fun h x hx => (mem_union.mp hx).elim (h.1 x) (h.2 x)
  let e : LinearMap.ker f ≃ₗ[Bit] LinearMap.ker (test r (D ∪ O)) :=
    { toFun := fun a => ⟨a.val.val, (hu _).mpr ⟨a.val.property, (hk _).mp a.property⟩⟩
      invFun := fun a => ⟨⟨a.val, ((hu _).mp a.property).1⟩, (hk _).mpr ((hu _).mp a.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := f.finrank_range_add_finrank_ker
  rw [e.finrank_eq] at h
  change Module.finrank Bit (LinearMap.range f) + defect r (D ∪ O) = defect r D at h
  have h1 := rank_nullity r D
  have h2 := rank_nullity r (D ∪ O)
  change obsRank r (D ∪ O) - obsRank r D = Module.finrank Bit (LinearMap.range f)
  omega

theorem Plan.survives (a : Plan m r) (i : ℕ) (hi : i < a.h) :
    a.target i ∈ a.live i := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, fun j hj => ?_⟩
  rw [a.canonical i hi]
  have hji := mem_range.mp hj
  exact fun he => (ne_of_gt hji) (a.injective hi (hji.trans hi) he)

/-- Oriented rank. For the dual use the matroid identity
r*(O) = |O| + r(U ∖ O) - r(U). -/
def Plan.orientedRank (a : Plan m r) (i : ℕ) (O : Finset (Point m)) : ℕ :=
  let D := a.zeros i
  let U := a.live i
  if a.rev i then O.card + minorRank r D (U \ O) - minorRank r D U
  else minorRank r D O

/-- Probability that the column at the canonical point of the selected
fiber is spanned by the other sampled columns. -/
def Plan.column (a : Plan m r) (i : ℕ) (p : ℝ) : ℝ :=
  iid p (fun O : Finset (a.live i) =>
    let S := (O.map (Function.Embedding.subtype (· ∈ a.live i))).erase (a.target i)
    if a.orientedRank i (insert (a.target i) S) = a.orientedRank i S then 1 else 0)

/-- The mask type consists of subsets of the surviving coordinates. -/
def minorProfile (r : ℕ) (D U : Finset (Point m)) (fib : ℝ) : Signed.Profile :=
  ⟨(minorRank r D U : ℝ) / U.card, 0, fib,
    fun p => iid p (fun O : Finset U =>
      (O.card : ℝ) - minorRank r D (O.map (Function.Embedding.subtype (· ∈ U)))) / U.card⟩

def initial (m r : ℕ) : Signed.Profile :=
  ⟨rate m r, 0, M m r, fun p => iid p (redundancy m r) / N m⟩

/-- Unsmoothed data. Every profile after the initial one is determined by
the actual shortened and punctured sets. -/
def Plan.base (a : Plan m r) (i : ℕ) : Signed.Profile :=
  if i = 0 then initial m r
  else minorProfile r (a.zeros i) (a.live i) (M m r - i)

def Plan.loss (a : Plan m r) (i : ℕ) : ℝ :=
  let A := (a.base i).orient (a.rev i)
  let B := (a.base (i+1)).orient (a.rev i)
  A.fibers * A.rate - B.fibers * B.rate

def Plan.state (a : Plan m r) (i : ℕ) : Signed.Profile :=
  let wi := width m r + (∑ j ∈ range i, (κ m r * a.loss j / (100 * m) - 8 * τ m r j)) / M m r
  {a.base i with width := wi}

theorem Plan.start (a : Plan m r) : a.state 0 = {initial m r with width := width m r} := by
  simp [Plan.state, Plan.base]

theorem Plan.count (a : Plan m r) (i : ℕ) :
    (a.state i).fibers = M m r - i := by
  change (a.base i).fibers = _
  unfold Plan.base
  split
  next h => rw [h, Nat.cast_zero, sub_zero]; rfl
  next => rfl

theorem Plan.orientedCount (a : Plan m r) (i : ℕ) (rev : Bool) :
    ((a.state i).orient rev).fibers = M m r - i := by
  cases rev <;> exact a.count i

theorem Plan.rate_change (a : Plan m r) (i : ℕ) :
    let A := (a.state i).orient (a.rev i)
    let B := (a.state (i+1)).orient (a.rev i)
    B.fibers * (B.rate - A.rate) = A.rate - a.loss i := by
  have he : a.loss i =
      ((a.state i).orient (a.rev i)).fibers * ((a.state i).orient (a.rev i)).rate -
      ((a.state (i+1)).orient (a.rev i)).fibers * ((a.state (i+1)).orient (a.rev i)).rate := by
    unfold Plan.loss
    cases a.rev i <;> rfl
  dsimp only
  rw [he, a.orientedCount, a.orientedCount, Nat.cast_add, Nat.cast_one]
  ring

theorem Plan.width_change (a : Plan m r) (i : ℕ) :
    M m r * ((a.state (i+1)).width - (a.state i).width) =
      κ m r * a.loss i / (100 * m) - 8 * τ m r i := by
  have hm : 0 < M m r := by unfold M; positivity
  simp only [Plan.state, sum_range_succ]
  field_simp
  ring

/-- At each step, the chosen orientation and label must have a maximizing
density. If this maximum exceeds the initial width, the input must provide the
actual normalized rank comparison and all applicable size bounds. -/
def Plan.contact (a : Plan m r) (i : ℕ) : Prop :=
  let A := (a.state i).orient (a.rev i)
  let B := (a.state (i+1)).orient (a.rev i)
  ∃ p ∈ Set.Icc (0:ℝ) 1,
    (∀ q ∈ Set.Icc (0:ℝ) 1, (a.state i).gap q ≤ A.gap p) ∧
    (width m r < A.gap p → Signed.Step m (M m r) (a.state (i+1)).fibers
      A.rate B.rate (a.state i).width (a.state (i+1)).width p (a.loss i)
      (κ m r) (τ m r i) (a.column i p) (A.red p) (B.red p))

theorem Plan.local_input (a : Plan m r) (i : ℕ) (hc : a.contact i) :
    Signed.LocalInput m (M m r) (κ m r) (width m r) (a.state i) (a.state (i+1)) := by
  rintro ⟨q,hq,hbad⟩
  obtain ⟨p,hp,hmax,hstep⟩ := hc
  have hh := hbad.trans_le (hmax q hq)
  exact ⟨a.rev i,p,hp,hh,a.loss i,τ m r i,a.column i p,hstep hh⟩

end History

/-- Comparison conditions on the selected RM minors. The final proof uses
this construction on the central band and treats its complement directly. -/
def ComparisonInput (m r : ℕ) : Prop :=
  ∃ a : History.Plan m r, (∀ i < a.h, a.contact i) ∧
    Signed.TerminalInput (a.state a.h) (width m r)

theorem critical_middle (m r : ℕ) (h : ComparisonInput m r) :
    iid (rate m r) (mean m r) / N m ≤ (1 + Real.log 2) * width m r := by
  obtain ⟨a,hs,ht⟩ := h
  have hr : (a.state 0).rate ∈ Set.Icc (0:ℝ) 1 := by rw [a.start]; exact rate_mem m r
  have hw : (a.state 0).width = width m r := by rw [a.start]
  have hcrit := Signed.critical a.state a.h (width_pos m r).le hr hw
    (fun i hi => a.local_input i (hs i hi)) ht
  rw [a.start] at hcrit
  rw [critical_identity]
  exact hcrit

theorem critical_iid (m r : ℕ) (h : scale m ≤ balance m r → ComparisonInput m r) :
    iid (rate m r) (mean m r) ≤ 8 * (N m : ℝ) ^ (1 - 21 / 1000000 : ℝ) := by
  rw [← scale_mul]
  have hn := N_pos_cast m
  have hs : 0 ≤ scale m := by unfold scale; positivity
  by_cases hb : scale m ≤ balance m r
  · have hh := critical_middle m r (h hb)
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have h1 : (1 + Real.log 2) * width m r ≤ 2 * width m r :=
      mul_le_mul_of_nonneg_right (by linarith only [hl]) (width_pos m r).le
    have h2 : (1 + Real.log 2) * width m r ≤ 8 * scale m := by
      linarith only [h1, width_le m r]
    have h3 := (div_le_iff₀ hn).mp (hh.trans h2)
    linarith only [h3]
  · have h1 := mul_le_mul_of_nonneg_left (le_of_not_ge hb) hn.le
    linarith only [critical_trivial m r, h1, mul_nonneg hn.le hs]

end
end RM

