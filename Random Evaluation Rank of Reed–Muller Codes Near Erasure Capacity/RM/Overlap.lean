import RM.Code
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Second moments after revealing a prescribed number of coordinates.
The recursive expectation below is over the number of successes in
independent Bernoulli trials. A function of that count is symmetric.
-/

noncomputable section
namespace RM.Overlap

def shift (f : ℕ → ℝ) (k : ℕ) := f (k+1)

def avg (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => (1-p) * avg p n f + p * avg p n (shift f)

theorem avg_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ i ≤ n, f i ≤ g i) : avg p n f ≤ avg p n g := by
  induction n generalizing f g with
  | zero => exact h 0 (Nat.zero_le _)
  | succ n ih =>
    rw [avg, avg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega)))
      (by linarith)) (mul_le_mul_of_nonneg_left
        (ih (fun i hi => show f (i+1) ≤ g (i+1) from h _ (by omega))) hp)

theorem avg_agree {p : ℝ} {n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ i ≤ n, f i = g i) : avg p n f = avg p n g := by
  induction n generalizing f g with
  | zero => exact h 0 (Nat.zero_le _)
  | succ n ih =>
    rw [avg, avg, ih (f:=f) (g:=g) (fun i hi => h i (by omega)),
        ih (f:=shift f) (g:=shift g) (fun i hi => h (i+1) (by omega))]

theorem avg_affine (p a b : ℝ) (n : ℕ) :
    avg p n (fun j => a + b * j) = a + b * (n * p) := by
  induction n generalizing a with
  | zero => simp [avg]
  | succ n ih =>
    rw [avg, show shift (fun j => a + b * j) =
      fun (j : ℕ) => (a+b) + b * j by ext j; simp [shift]; ring, ih, ih]
    push_cast
    ring

theorem avg_two (p a b : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    avg p n (fun j => a * f j + b * g j) = a * avg p n f + b * avg p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [ih,
      show shift (fun j => a*f j + b*g j) = (fun j => a * shift f j + b * shift g j) from rfl,
      ih (shift f) (shift g)]
    ring

theorem avg_const (p a : ℝ) (n : ℕ) : avg p n (fun _ => a) = a := by
  simpa using avg_affine p a 0 n

theorem avg_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg p n f := by
  rw [← avg_const p 0 n]
  exact avg_mono hp hp' (fun i _ => hf i)

theorem discrete_jensen {u d : ℕ} (hu : u ≤ d) (hd : 0 < d)
    (f : ℕ → ℝ) (hc : ∀ k, k+2 ≤ d → 2 * f (k+1) ≤ f k + f (k+2)) :
    f u ≤ avg ((u:ℝ)/d) d f := by
  let D (j : ℕ) := f (j+1) - f j
  have step (i j : ℕ) (h : i ≤ j) (hj : j < d) : D i ≤ D j := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      apply le_trans (ih (by omega))
      unfold D
      linarith [hc k (by omega)]
  let b := D (u-1)
  let a := f u - b * u
  have he : a + b * u = f u := by unfold a; ring
  have low (j : ℕ) (hj : j ≤ d) : a + b * j ≤ f j := by
    rcases le_total u j with h|h
    · induction j, h using Nat.le_induction with
      | base => exact he.le
      | succ k hk ih =>
        have hb : b ≤ f (k+1) - f k := step (u-1) k (by omega) (by omega)
        push_cast
        linarith [ih (by omega)]
    · have haux (l : ℕ) (hl : j+l=u) : a + b * j ≤ f j := by
        induction l generalizing j with
        | zero => simpa [show j=u by omega] using he.le
        | succ k ih =>
          have hb : f (j+1) - f j ≤ b := step j (u-1) (by omega) (by omega)
          have hi := ih (j+1) (by omega) (by omega) (by omega)
          push_cast at hi
          linarith
      exact haux (u-j) (by omega)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := avg_mono (p := (u:ℝ)/d) (by positivity)
    ((div_le_one hd').mpr (by exact_mod_cast hu)) (f := fun i => a + b*i) (g := f) low
  rw [avg_affine, mul_div_cancel₀ _ hd'.ne', he] at h
  exact h


private theorem from_zero (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ x : ℝ, 0 < x → x < 1 → ∃ z, HasDerivAt f z x ∧ 0 ≤ z)
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) : f 0 ≤ f v := by
  have der (x : ℝ) (hx : x ∈ interior (Set.Icc (0:ℝ) 1)) :
      HasDerivAt f (deriv f x) x ∧ 0 ≤ deriv f x := by
    rw [interior_Icc] at hx
    obtain ⟨z,hz,hz'⟩ := h x hx.1 hx.2
    rw [hz.deriv]
    exact ⟨hz,hz'⟩
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf.continuousOn
    (fun x hx => (der x hx).1.differentiableAt.differentiableWithinAt) (fun x hx => (der x hx).2)
  exact hm (Set.left_mem_Icc.mpr zero_le_one) ⟨hv,hv'⟩ hv

private theorem secant {t v : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    2*t*v ≤ (1+v)^t - (1-v)^t := by
  let f (z : ℝ) := (1+z)^t - (1-z)^t - 2*t*z
  have hf : Continuous f := by
    unfold f
    exact (((continuous_const.add continuous_id').rpow_const (fun _ => Or.inr ht.le)).sub
      ((continuous_const.sub continuous_id').rpow_const (fun _ => Or.inr ht.le))).sub
      (continuous_const.mul continuous_id')
  have h (x : ℝ) (hx : 0 < x) (hx' : x < 1) : ∃ z, HasDerivAt f z x ∧ 0 ≤ z := by
    have d := ((((hasDerivAt_id' x).const_add 1).rpow_const (p:=t)
        (Or.inl (by dsimp; linarith))).sub
        (((hasDerivAt_id' x).const_sub 1).rpow_const (p:=t)
        (Or.inl (by dsimp; linarith)))).sub ((hasDerivAt_id' x).const_mul (2*t))
    refine ⟨_, d, ?_⟩
    have hprod := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (mul_pos (by linarith : 0 < 1 + x) (by linarith : 0 < 1 - x))
      (by nlinarith) (by linarith : t-1 ≤ 0)
    rw [Real.mul_rpow (by linarith) (by linarith)] at hprod
    have hs : 2 ≤ (1+x)^(t-1) + (1-x)^(t-1) := by
      have ha := Real.rpow_pos_of_pos (by linarith : 0 < 1+x) (t-1)
      have hb := Real.rpow_pos_of_pos (by linarith : 0 < 1-x) (t-1)
      nlinarith [sq_nonneg ((1+x)^(t-1) - (1-x)^(t-1))]
    linarith only [mul_le_mul_of_nonneg_left hs ht.le]
  have h' := from_zero f hf h hv hv'
  simp [f] at h'
  linarith


private theorem two_normal {t v : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (1+t*v^2)^((1+t)/2) ≤ ((1+v)^(1+t)+(1-v)^(1+t))/2 := by
  let f (z : ℝ) := ((1+z)^(1+t) + (1-z)^(1+t)) / 2 - (1+t*z^2)^((1+t)/2)
  have hf : Continuous f := by
    unfold f
    refine Continuous.sub (Continuous.div_const (Continuous.add ?_ ?_) _) ?_
    · exact (continuous_const.add continuous_id').rpow_const (fun _ => Or.inr (by linarith))
    · exact (continuous_const.sub continuous_id').rpow_const (fun _ => Or.inr (by linarith))
    · exact (continuous_const.add (continuous_const.mul (continuous_id'.pow 2))).rpow_const
        (fun _ => Or.inr (by linarith))
  have h (x : ℝ) (hx : 0 < x) (hx' : x < 1) : ∃ z, HasDerivAt f z x ∧ 0 ≤ z := by
    have d := (((((hasDerivAt_id' x).const_add 1).rpow_const (p:=1+t)
        (Or.inr (by linarith))).add
        (((hasDerivAt_id' x).const_sub 1).rpow_const (p:=1+t)
        (Or.inr (by linarith)))).div_const 2).sub
        (((((hasDerivAt_id' x).pow 2).const_mul t).const_add 1).rpow_const
          (p:=(1+t)/2) (Or.inl (by dsimp; positivity)))
    refine ⟨_, d, ?_⟩
    have hsec := secant ht ht' hx.le hx'.le
    have hub := Real.rpow_le_one_of_one_le_of_nonpos
      (show 1 ≤ 1+t*x^2 by nlinarith [mul_nonneg ht.le (sq_nonneg x)])
      (show (1+t)/2-1 ≤ 0 by linarith)
    simp only [show 1+t-1=t by ring, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    linarith only [mul_le_mul_of_nonneg_left hsec (show 0 ≤ 1+t by positivity),
      mul_le_mul_of_nonneg_left hub (show 0 ≤ t*x*(1+t) by positivity)]
  have h' := from_zero f hf h hv hv'
  simp [f] at h'
  linarith


def form (t a b c e : ℝ) :=
  ((1+t)*(a*c+b*e)+(1-t)*(a*e+b*c))/4

def meanPow (t a b : ℝ) := ((a^(1+t)+b^(1+t))/2)^((1+t)⁻¹)

private theorem two_ordered {t a b : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ b)
    (hab : b ≤ a) : form t a b a b ≤ meanPow t a b ^ 2 := by
  have ha := hb.trans hab
  by_cases ha' : a = 0
  · have hb' : b = 0 := by linarith
    simp [ha',hb',form,sq_nonneg]
  let m := (a+b)/2
  let v := (a-b)/(a+b)
  have hp : 0 < a+b := by linarith [lt_of_le_of_ne ha (Ne.symm ha')]
  have hm : 0 < m := by unfold m; positivity
  have hv : 0 ≤ v := div_nonneg (by linarith) hp.le
  have hv' : v ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hv1 : m*(1+v) = a := by unfold m v; field_simp; ring
  have hv2 : m*(1-v) = b := by unfold m v; field_simp; ring
  have hf : form t a b a b = m^2*(1+t*v^2) := by
    unfold form
    conv_lhs => rw [← hv1, ← hv2]
    ring
  rw [hf]
  have hbase := two_normal ht ht' hv hv'
  have hex : 0 < 1+t := by positivity
  have hmp : 0 ≤ (a^(1+t)+b^(1+t))/2 := by positivity
  refine (Real.rpow_le_rpow_iff (by positivity) (sq_nonneg _) (half_pos hex)).mp ?_
  have hpow (z : ℝ) (hz : 0 ≤ z) : (z^2)^((1+t)/2) = z^(1+t) := by
    rw [← Real.rpow_natCast_mul hz]
    push_cast
    ring_nf
  rw [Real.mul_rpow (sq_nonneg _) (by positivity), hpow m hm.le,
      hpow (meanPow t a b) (by unfold meanPow; positivity)]
  unfold meanPow
  rw [Real.rpow_inv_rpow hmp hex.ne']
  apply le_trans (mul_le_mul_of_nonneg_left hbase (by positivity))
  rw [← hv1,← hv2, Real.mul_rpow hm.le (by positivity),
    Real.mul_rpow hm.le (by linarith)]
  exact le_of_eq (by ring)


theorem two_point {t a b : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : form t a b a b ≤ meanPow t a b ^ 2 := by
  rcases le_total b a with h|h
  · exact two_ordered ht ht' hb h
  · rw [show form t a b a b = form t b a b a by unfold form; ring,
        show meanPow t a b = meanPow t b a by unfold meanPow; rw [add_comm (a^(1+t))]]
    exact two_ordered ht ht' ha h

theorem two_cross {t a b c e : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    form t a b c e ≤ meanPow t a b * meanPow t c e := by
  have hcs : form t a b c e ^ 2 ≤ form t a b a b * form t c e c e := by
    unfold form
    linarith only [mul_nonneg ht.le (sq_nonneg (a*e-b*c))]
  have hf : 0 ≤ form t c e c e := by unfold form; have := sub_nonneg.mpr ht'; positivity
  have hsq := hcs.trans (mul_le_mul (two_point ht ht' ha hb)
    (two_point ht ht' hc he) hf (sq_nonneg _))
  rw [← mul_pow] at hsq
  exact le_of_sq_le_sq hsq (by unfold meanPow; positivity)

theorem form_mono {t u v w z a b c e : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : u ≤ a*c) (hv : v ≤ b*e) (hw : w ≤ a*e) (hz : z ≤ b*c) :
    ((1+t)*(u+v)+(1-t)*(w+z))/4 ≤ form t a b c e := by
  unfold form
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hu hv) (by linarith))
      (mul_le_mul_of_nonneg_left (add_le_add hw hz) (by linarith))) (by norm_num)


def half (f : ℕ → ℝ) (i : ℕ) := (f i + f (i+1))/2

theorem avg_last (n : ℕ) (f : ℕ → ℝ) :
    avg (1/2) (n+1) f = avg (1/2) n (half f) := by
  rw [avg, show half f = (fun i => (1-1/2)*f i + (1/2)*shift f i) by
        ext i; unfold half shift; ring, avg_two]

def tail (n : ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  avg (1/2) n (fun j => f (k+j))

theorem tail_step (n : ℕ) (f : ℕ → ℝ) :
    tail (n+1) f = half (tail n f) := by
  ext i
  simp only [tail, half, avg]
  change (1-1/2)*avg (1/2) n (fun j => f (i+j)) + 1/2*avg (1/2) n (fun j=>f (i+(j+1))) = _
  rw [show (fun k => f (i+(k+1))) = (fun k => f (i+1+k)) by
    ext k; congr 1; omega]
  ring

theorem tail_shift (n : ℕ) (f : ℕ → ℝ) :
    tail n (shift f) = shift (tail n f) := by
  ext i
  change avg (1/2) n (fun k => f (i+k+1)) = avg (1/2) n (fun k => f (i+1+k))
  congr 1
  ext k
  congr 1
  omega

/-- Average product of conditional means after k out of d fair bits are revealed. -/
def pair (d : ℕ) (f g : ℕ → ℝ) (k : ℕ) :=
  avg (1/2) k (fun j => tail (d-k) f j * tail (d-k) g j)

theorem pair_convex (d : ℕ) (f : ℕ → ℝ) (k : ℕ) (hk : k+2 ≤ d) :
    2 * pair d f f (k+1) ≤ pair d f f k + pair d f f (k+2) := by
  unfold pair
  rw [avg_last k, avg_last (k+1), avg_last k (half _),
      show d-k = d-(k+2)+1+1 by omega, show d-(k+1) = d-(k+2)+1 by omega,
      tail_step, tail_step, tail_step]
  let g := tail (d-(k+2)) f
  let a := fun j => half (half g) j * half (half g) j
  let b := half (fun j => half g j * half g j)
  let c := half (half (fun j => g j * g j))
  have h := avg_mono (p := 1/2) (by norm_num) (by norm_num) (n := k)
    (f:=fun i => 2*b i+0*b i) (g:=fun i => 1*a i+1*c i)
    (fun i _ => by
      unfold a b c half
      linarith only [sq_nonneg (g i - 2*g (i+1) + g (i+2))])
  rw [avg_two,avg_two] at h
  simp only [zero_mul,add_zero,one_mul] at h
  exact h


theorem avg_sum (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    avg p n (fun i => f i + g i) = avg p n f + avg p n g := by
  simpa only [one_mul] using avg_two p 1 1 n f g

theorem avg_mul (p a : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avg p n (fun i => a * f i) = a * avg p n f := by
  simpa only [zero_mul,add_zero] using avg_two p a 0 n f f

theorem avg_div (p a : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avg p n (fun i => f i / a) = avg p n f / a := by
  simp only [div_eq_inv_mul, avg_mul]

theorem pair_expose (d : ℕ) (f g : ℕ → ℝ) (k : ℕ) :
    pair (d+1) f g (k+1) = (pair d f g k + pair d (shift f) (shift g) k)/2 := by
  unfold pair
  rw [avg_last, tail_shift, tail_shift, Nat.succ_sub_succ_eq_sub]
  unfold half
  rw [avg_div,avg_sum]
  rfl

theorem pair_hide (d : ℕ) (f g : ℕ → ℝ) (k : ℕ) (hk : k ≤ d) :
    pair (d+1) f g k = (pair d f g k + pair d (shift f) (shift g) k +
      pair d f (shift g) k + pair d (shift f) g k)/4 := by
  unfold pair
  rw [show d+1-k=d-k+1 by omega,tail_step,tail_step,tail_shift,tail_shift]
  rw [← avg_sum, ← avg_sum, ← avg_sum, ← avg_div]
  apply avg_agree
  intro i _
  unfold half shift
  ring

def noise (p : ℝ) (d : ℕ) (f g : ℕ → ℝ) := avg p d (pair d f g)

theorem noise_step (p : ℝ) (d : ℕ) (f g : ℕ → ℝ) :
    noise p (d+1) f g = ((1+p)*(noise p d f g + noise p d (shift f) (shift g)) +
      (1-p)*(noise p d f (shift g) + noise p d (shift f) g))/4 := by
  unfold noise
  rw [avg]
  rw [avg_agree (p:=p) (n:=d) (f:=pair (d+1) f g)
    (g:=fun k => (pair d f g k + pair d (shift f) (shift g) k +
      pair d f (shift g) k + pair d (shift f) g k)/4) (pair_hide d f g)]
  rw [show shift (pair (d+1) f g) = (fun k => (pair d f g k +
    pair d (shift f) (shift g) k)/2) by ext k; exact pair_expose d f g k]
  simp only [avg_div,avg_sum]
  ring


def normPow (p : ℝ) (d : ℕ) (f : ℕ → ℝ) :=
  (avg (1/2) d (fun i => f i ^ (1+p))) ^ ((1+p)⁻¹)

theorem norm_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (p : ℝ) (d : ℕ) :
    0 ≤ normPow p d f := by
  exact Real.rpow_nonneg (avg_nonneg (by norm_num) (by norm_num) _ _
    (fun i => Real.rpow_nonneg (hf i) _)) _

theorem norm_step {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (p : ℝ) (hp : 0 < p) (d : ℕ) :
    normPow p (d+1) f = meanPow p (normPow p d f) (normPow p d (shift f)) := by
  unfold normPow meanPow
  have ha (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) :
      0 ≤ avg (1/2) d (fun i => g i ^ (1+p)) :=
    avg_nonneg (by norm_num) (by norm_num) _ _ (fun i => Real.rpow_nonneg (hg i) _)
  rw [avg, Real.rpow_inv_rpow (ha f hf) (by positivity),
    Real.rpow_inv_rpow (ha (shift f) (fun i => hf (i+1))) (by positivity)]
  congr 1
  change _ + 1/2 * avg (1/2) d (fun i => shift f i ^ (1+p)) = _
  ring

/-- Bilinear hypercontractivity for nonnegative symmetric functions.
The Bernoulli parameter is the proportion of shared coordinates. -/
theorem hyper {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (d : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    noise p d f g ≤ normPow p d f * normPow p d g := by
  induction d generalizing f g with
  | zero =>
    change f 0*g 0 ≤ (f 0 ^ (1+p))^((1+p)⁻¹) * (g 0 ^ (1+p))^((1+p)⁻¹)
    rw [Real.rpow_rpow_inv (hf 0) (by positivity),
      Real.rpow_rpow_inv (hg 0) (by positivity)]
  | succ d ih =>
    have hsf (i : ℕ) : 0 ≤ shift f i := hf (i+1)
    have hsg (i : ℕ) : 0 ≤ shift g i := hg (i+1)
    rw [noise_step,norm_step hf p hp d,norm_step hg p hp d]
    exact (form_mono hp.le hp' (ih f g hf hg) (ih _ _ hsf hsg)
      (ih _ _ hf hsg) (ih _ _ hsf hg)).trans
      (two_cross hp hp' (norm_nonneg hf p d) (norm_nonneg hsf p d)
        (norm_nonneg hg p d) (norm_nonneg hsg p d))

/-- The fair binomial lower tail at any integral cutoff. -/
def ball (r : ℤ) (i : ℕ) : ℝ := if (i:ℤ) ≤ r then 1 else 0
def rate (d : ℕ) (r : ℤ) := avg (1/2) d (ball r)

theorem ball_nonneg (r : ℤ) (i : ℕ) : 0 ≤ ball r i := by
  unfold ball; split <;> norm_num

theorem rate_nonneg (d : ℕ) (r : ℤ) : 0 ≤ rate d r :=
  avg_nonneg (by norm_num) (by norm_num) _ _ (ball_nonneg r)

theorem rate_le_one (d : ℕ) (r : ℤ) : rate d r ≤ 1 := by
  rw [← avg_const (1/2) 1 d]
  exact avg_mono (by norm_num) (by norm_num) (fun i _ => by unfold ball; split <;> norm_num)

theorem tail_ball (r : ℤ) (d i : ℕ) :
    tail d (ball r) i = rate d (r-i) := by
  apply avg_agree
  intro j _
  unfold ball
  have h : ((i+j:ℕ):ℤ) ≤ r ↔ (j:ℤ) ≤ r-i := by omega
  simp only [h]


theorem average_tail (n u : ℕ) (f : ℕ → ℝ) :
    avg (1/2) u (tail n f) = avg (1/2) (n+u) f := by
  induction u generalizing n with
  | zero => simp [avg,tail]
  | succ u ih =>
    rw [avg_last,← tail_step,ih,show n+1+u=n+(u+1) by omega]

/-- First equality of the cell-moment estimate. -/
theorem first_moment {d u : ℕ} (hu : u ≤ d) (r : ℤ) :
    avg (1/2) u (fun i => rate (d-u) (r-i)) = rate d r := by
  rw [show (fun i : ℕ => rate (d-u) (r-i)) = tail (d-u) (ball r) by
        ext i; rw [tail_ball], average_tail,Nat.sub_add_cancel hu]
  rfl

theorem norm_ball {p : ℝ} (hp : 0 < p) (d : ℕ) (r : ℤ) :
    normPow p d (ball r) = (rate d r)^((1+p)⁻¹) := by
  have hb : (fun i => ball r i ^ (1+p)) = ball r := by
    ext i
    unfold ball
    split
    · exact Real.one_rpow _
    · exact Real.zero_rpow (by positivity)
  unfold normPow rate
  rw [hb]

def rho (d u : ℕ) : ℝ := ((d:ℝ)-u)/(d+u)

/-- Second inequality of the cell-moment estimate, for all cutoffs.
In particular r can be the integer r₀ − t_z. -/
theorem second_moment {d u : ℕ} (hu : u ≤ d) (hd : 0 < d) (r : ℤ) :
    avg (1/2) u (fun i => rate (d-u) (r-i)^2) ≤ (rate d r)^(1+rho d u) := by
  have hd' : 0 < (d:ℝ) := by positivity
  by_cases hu0 : u = 0
  · subst u
    have hr : rho d 0 = 1 := by unfold rho; simp [hd'.ne']
    simp [hr,avg,show (1:ℝ)+1=2 by norm_num]
  let p := (u:ℝ)/d
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hd').mpr (by exact_mod_cast hu)
  have hc := discrete_jensen hu hd _ (pair_convex d (ball r))
  have hh := hyper hp hp' d (ball r) (ball r) (ball_nonneg r) (ball_nonneg r)
  have hex : (1+p)⁻¹+(1+p)⁻¹=1+rho d u := by
    unfold p rho
    field_simp
    ring
  rw [norm_ball hp,← Real.rpow_add_of_nonneg (rate_nonneg d r)
    (by positivity) (by positivity),hex] at hh
  have h := hc.trans hh
  unfold pair at h
  simp only [tail_ball,← sq] at h
  exact h


open Finset

/-- Connect the recursive mean to the uniform distribution on subsets. -/
theorem fair_powerset {E : Type} (s : Finset E) (f : ℕ → ℝ) :
    avg (1/2) s.card f = (∑ T ∈ s.powerset, f T.card) / 2^s.card := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [avg]
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx, avg, ih, ih, sum_powerset_insert hx, pow_succ]
    have h : (∑ T ∈ s.powerset, f (insert x T).card) =
        ∑ T ∈ s.powerset, shift f T.card := by
      exact sum_congr rfl fun T ht => by
        rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) hx)]; rfl
    rw [h]
    ring

/-- Nonnegative cutoffs give exactly the rate defined by the monomial index set. -/
theorem code_rate (d r : ℕ) : rate d r = (RM.K d r : ℝ) / RM.N d := by
  have h := fair_powerset (univ : Finset (Fin d)) (ball r)
  rw [card_univ, Fintype.card_fin, powerset_univ] at h
  unfold rate
  rw [h]
  unfold RM.N RM.K RM.Index ball
  rw [Fintype.card_subtype]
  simp

theorem avg_sub (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    avg p n (fun i => f i - g i) = avg p n f - avg p n g := by
  simpa only [one_mul,neg_mul,sub_eq_add_neg] using avg_two p 1 (-1) n f g

def rankFloor (c ε l : ℝ) := min l c - ε * l * (1-l)

theorem one_floor {c ε : ℝ} (hc : 0 < c) (he : 0 ≤ ε) (l L : ℝ) :
    (l - l^2/(4*c)) - ε * ((1-2*L)*l+L^2) ≤ rankFloor c ε l := by
  have h : l - l^2/(4*c) ≤ min l c := by
    apply le_min
    · exact sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))
    · rw [sub_le_comm, le_div_iff₀ (by positivity)]
      linarith only [sq_nonneg (l-2*c)]
  unfold rankFloor
  linarith only [h, mul_nonneg he (sq_nonneg (l-L))]

theorem average_floor {c ε : ℝ} (hc : 0 < c) (he : 0 ≤ ε)
    {d u : ℕ} (hu : u ≤ d) (hd : 0 < d) (r : ℤ) :
    rate d r - (rate d r)^(1+rho d u)/(4*c) - ε * rate d r * (1-rate d r) ≤
      avg (1/2) u (fun i => rankFloor c ε (rate (d-u) (r-i))) := by
  let L := rate d r
  let l := fun i : ℕ => rate (d-u) (r-i)
  have h := avg_mono (p := 1/2) (by norm_num) (by norm_num) (n:=u)
    (f:=fun i => (l i - (l i)^2/(4*c))-ε*((1-2*L)*l i+L^2))
    (g:=fun i => rankFloor c ε (l i)) (fun i _ => one_floor hc he (l i) L)
  rw [avg_sub,avg_sub,avg_div,avg_mul,avg_sum,avg_mul,avg_const] at h
  have hfirst : avg (1/2) u l = L := first_moment hu r
  rw [hfirst] at h
  change L - L^(1+rho d u)/(4*c) - ε * L * (1-L) ≤ _
  refine le_trans ?_ h
  have hh : avg (1/2) u (fun i => (l i)^2) / (4*c) ≤ L^(1+rho d u)/(4*c) :=
    div_le_div_of_nonneg_right (second_moment hu hd r) (by positivity)
  linarith only [hh]

