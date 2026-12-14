import RM.Noise

/-! A covariance identity for arbitrary finite Bernoulli products. -/
namespace RM.Noise
open Finset Support
noncomputable section
variable {E : Type} [DecidableEq E]

omit [DecidableEq E] in
theorem avg_sum {I : Type} (S : Finset E) (p : ℝ) (A : Finset I)
    (f : I → Finset E → ℝ) :
    avg S p (fun O => ∑ j ∈ A, f j O) = ∑ j ∈ A, avg S p (f j) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]

omit [DecidableEq E] in
theorem avg_mul (S : Finset E) (p z : ℝ) (f : Finset E → ℝ) :
    avg S p (fun O => z * f O) = z * avg S p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq E] in
theorem avg_deriv (S : Finset E) (p : ℝ) (f : ℝ → Finset E → ℝ)
    (d : Finset E → ℝ) (t : ℝ) (hf : ∀ O, HasDerivAt (fun z => f z O) (d O) t) :
    HasDerivAt (fun z => avg S p (f z)) (avg S p d) t := by
  unfold avg
  exact HasDerivAt.fun_sum fun O _ => (hf O).const_mul _

def hit (f : Finset E → ℝ) (k : E) (O : Finset E) : ℝ :=
  bit O k * diff f k O

theorem hit_avg {k : E} {S : Finset E} (hk : k ∈ S) (p : ℝ)
    (f : Finset E → ℝ) : avg S p (hit f k) = p * avg S p (diff f k) := by
  have he (O : Finset E) : diff f k (O.erase k) = diff f k O := by
    by_cases h : k ∈ O
    · simp [diff,insert_erase h,insert_eq_of_mem h]
    · simp [diff,erase_eq_of_notMem h]
  have h := Mask.present S k hk p (diff f k)
  simp only [he] at h
  unfold hit
  simpa only [bit,ite_mul,one_mul,zero_mul] using h

theorem centered {k : E} {S : Finset E} (hk : k ∈ S) (p : ℝ)
    (f h : Finset E → ℝ) (hh : ∀ O, h (O.erase k) = h O) :
    avg S p (fun O => f O * ((bit O k - p) * h O)) =
      (1-p) * avg S p (fun O => hit f k O * h O) := by
  have hz : avg S p (fun O => (bit O k-p) * (f (O.erase k) * h O)) = 0 := by
    have h₀ := Mask.present S k hk p (fun O => f O * h O)
    simp only [hh] at h₀
    simp only [sub_mul,bit,ite_mul,one_mul,zero_mul]
    rw [show ∀ x y : Finset E → ℝ, avg S p (fun O => x O-y O) = avg S p x - avg S p y by
      intros; simp only [avg,mul_sub,sum_sub_distrib],avg_mul,h₀,sub_self]
  rw [← avg_mul]
  conv_rhs => rw [← add_zero (avg _ _ _), ← hz]
  unfold avg
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro O _
  by_cases hko : k ∈ O
  · simp only [bit,hit,diff,if_pos hko,insert_eq_of_mem hko]
    ring
  · simp only [bit,hit,if_neg hko,erase_eq_of_notMem hko]
    ring

def cross (S : Finset E) (p : ℝ) (f g : Finset E → ℝ) (t : ℝ) : ℝ :=
  avg S p (fun O => f O * expect S (bias p t O) g)

def flux (S : Finset E) (p : ℝ) (f g : Finset E → ℝ) (t : ℝ) : ℝ :=
  avg S p (fun O => ∑ k ∈ S, hit f k O * grad S (bias p t O) g k)

theorem endpoints (S : Finset E) (p : ℝ) (f g : Finset E → ℝ) :
    cross S p f g 1 = avg S p (fun O => f O * g O) ∧
    cross S p f g 0 = avg S p f * avg S p g := by
  constructor
  · apply Mask.agree
    intro O ho
    rw [one S ho]
  · have hb (O : Finset E) : bias p 0 O = fun _ => p := by funext j; simp [bias]
    simp only [cross,hb,const_bias,avg, sum_mul, mul_assoc]

theorem cross_deriv (S : Finset E) (p : ℝ) (f g : Finset E → ℝ) (t : ℝ) :
    HasDerivAt (cross S p f g) ((1-p) * flux S p f g t) t := by
  let d := fun O => ∑ k ∈ S, f O * ((bit O k - p) * grad S (bias p t O) g k)
  have he : (1-p)*flux S p f g t = avg S p d := by
    unfold flux d
    rw [avg_sum S p S (fun k O => hit f k O * grad S (bias p t O) g k),
      avg_sum S p S (fun k O => f O * ((bit O k - p) * grad S (bias p t O) g k)), mul_sum]
    exact sum_congr rfl fun k hk =>
      (centered hk p f (fun O => grad S (bias p t O) g k) (grad_erase hk p t g)).symm
  rw [he]
  apply avg_deriv S p (fun z O => f O * expect S (bias p z O) g)
  intro O
  have hb (k : E) : HasDerivAt (fun z => bias p z O k) (bit O k-p) t := by
    simpa only [bias,id_eq,one_mul] using
      (((hasDerivAt_id t).mul_const (bit O k - p)).const_add p)
  unfold d
  rw [← mul_sum]
  exact (derivative S (fun z => bias p z O) _ t hb g).const_mul _

/-- A common interior refresh parameter for the entire sum.
The substitution t = 1-u² cancels the later square-root loss. -/
theorem covariance (S J : Finset E) (p : ℝ) (F G : E → Finset E → ℝ) :
    ∃ u ∈ Set.Ioo (0:ℝ) 1,
      (∑ j ∈ J, (avg S p (fun O => F j O * G j O) - avg S p (F j) * avg S p (G j))) =
        (2*u*(1-p)) * ∑ j ∈ J, flux S p (F j) (G j) (1-u^2) := by
  let X := fun z => ∑ j ∈ J, cross S p (F j) (G j) z
  let Y := fun u : ℝ => X (1-u^2)
  let D := fun u : ℝ => ((1-p) * ∑ j ∈ J, flux S p (F j) (G j) (1-u^2)) * (-(2*u))
  have hd (u : ℝ) : HasDerivAt Y (D u) u := by
    have h₁ : HasDerivAt (fun z : ℝ => 1-z^2) (-(2*u)) u := by
      simpa using (((hasDerivAt_id u).pow 2).const_sub 1)
    have h₂ : HasDerivAt X ((1-p) * ∑ j ∈ J, flux S p (F j) (G j) (1-u^2)) (1-u^2) := by
      rw [mul_sum]
      exact HasDerivAt.fun_sum fun j _ => cross_deriv S p (F j) (G j) _
    exact h₂.comp u h₁
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope Y D (show (0:ℝ)<1 by norm_num)
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  refine ⟨u,hu,?_⟩
  have h₀ : Y 0 = ∑ j ∈ J, avg S p (fun O => F j O * G j O) := by
    simp only [Y,X,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
    exact sum_congr rfl fun j _ => (endpoints _ _ _ _).1
  have h₁ : Y 1 = ∑ j ∈ J, avg S p (F j) * avg S p (G j) := by
    simp only [Y,X,one_pow,sub_self]
    exact sum_congr rfl fun j _ => (endpoints _ _ _ _).2
  rw [h₀,h₁,sub_zero,div_one] at he
  rw [sum_sub_distrib]
  unfold D at he
  linarith only [he]

end
end RM.Noise
