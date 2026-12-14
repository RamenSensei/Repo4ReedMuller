import RM.Iso

/-! A one-sided logarithmic profile. It gives a weaker numerical constant
than the Gaussian profile, but preserves all the exponents in the result. -/
namespace RM.Iso
noncomputable section
open Real

def root (x : ℝ) : ℝ := √(1 - log x)
def shape (x : ℝ) : ℝ := x * (root x - 1)

theorem one_root {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 1 ≤ root x := by
  have hh : 1 ≤ 1 - log x := by linarith [log_nonpos hx hx']
  simpa only [Real.sqrt_one, root] using sqrt_le_sqrt hh

theorem root_sq {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : root x ^ 2 = 1 - log x :=
  sq_sqrt (by linarith [log_nonpos hx hx'])

theorem shape_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ shape x :=
  mul_nonneg hx (sub_nonneg.mpr (one_root hx hx'))

private theorem log_bound {x z : ℝ} (hz : 0 < z) (hx : z ≤ x) :
    z * x * (log x - log z)^2 ≤ 4 * (x-z)^2 := by
  have hxp := hz.trans_le hx
  have hsz := sqrt_pos.mpr hz
  have h := log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr hxp) hsz)
  rw [log_div (by positivity) hsz.ne', log_sqrt hxp.le, log_sqrt hz.le] at h
  have ha : √z * (log x - log z) ≤ 2 * (√x - √z) := by
    have hh := (le_div_iff₀ hsz).mp (show log x / 2 - log z / 2 + 1 ≤ √x / √z by linarith)
    linarith only [hh]
  have hb := pow_le_pow_left₀ (mul_nonneg hsz.le (sub_nonneg.mpr (log_le_log hz hx))) ha 2
  rw [mul_pow, sq_sqrt hz.le] at hb
  have hc : x ≤ (√x + √z)^2 := by
    nlinarith only [sq_sqrt hxp.le, sq_sqrt hz.le, hz,
      mul_nonneg (sqrt_nonneg x) (sqrt_nonneg z)]
  have he : x-z = (√x - √z)*(√x + √z) := by
    nlinarith only [sq_sqrt hxp.le, sq_sqrt hz.le]
  rw [he]
  linarith only [mul_le_mul hb hc hxp.le (sq_nonneg _)]

private theorem root_bound {x z : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    z*x*(root x - root z)^2 ≤ (x-z)^2 := by
  rcases hx.eq_or_lt with he | hp
  · rw [← he, mul_zero, zero_mul]
    exact sq_nonneg _
  have hlog : z*x*(log x - log z)^2 ≤ 4*(x-z)^2 := by
    rcases le_total z x with h | h
    · exact log_bound hz h
    · linarith only [log_bound hp h]
  have he : (root x - root z)*(root x + root z) = -(log x - log z) := by
    linarith only [root_sq hx hx', root_sq hz.le hz']
  have hb : (2:ℝ)^2 ≤ (root x + root z)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [one_root hx hx', one_root hz.le hz']) 2
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ z*x*(root x - root z)^2 by positivity)
  have he' := congrArg (fun u : ℝ => z*x*u^2) he
  linarith only [hc,he',hlog]

theorem tangent_error {x z : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2 * z * root z * (x * root z - x * root x) ≤ z * (x-z) + 2*(x-z)^2 := by
  have hent : z*x*(log x - log z) ≤ x*(x-z) := by
    rcases hx.eq_or_lt with he | hp
    · simp [← he]
    have h := log_le_sub_one_of_pos (div_pos hp hz)
    rw [log_div hp.ne' hz.ne'] at h
    have hh := (le_div_iff₀ hz).mp (show log x - log z + 1 ≤ x/z by linarith)
    linarith only [mul_le_mul_of_nonneg_left hh hx]
  linarith only [root_bound hz hz' hx hx', hent,
    congrArg (fun u : ℝ => z*x*u) (root_sq hx hx'),
    congrArg (fun u : ℝ => z*x*u) (root_sq hz.le hz')]


private theorem cover_gap {A C p q h Z : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (_hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hh : 0 ≤ h) (he : C^2 = A^2 + (4*h)^2) (ha' : A ≤ Z)
    (hh' : q*h ≤ Z) :
    p*q*h^2 ≤ Z*(C-A) := by
  have hn : 0 ≤ C-A := by nlinarith only [he, hc, ha, sq_nonneg (4*h)]
  have hu : C ≤ A + 4*h := by nlinarith only [he, hc, ha, hh, mul_nonneg ha hh]
  have hqA := mul_le_of_le_one_left ha hq'
  have ht := mul_le_mul_of_nonneg_left hu hq.le
  have hh1 : q*(C+A) ≤ 6*Z := by linarith only [ht,hqA,ha',hh']
  have hh2 : p*q*(C+A) ≤ 16*Z := by
    have := mul_le_of_le_one_left (show 0 ≤ q*(C+A) by positivity) hp'
    linarith only [this,hh1,ha,ha']
  have hh3 := mul_le_mul_of_nonneg_right hh2 hn
  linarith only [hh3, congrArg (fun u : ℝ => p*q*u) he]

theorem root_bit (p x y : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) :
    shape ((1-p)*x + p*y) ≤
      (1-p)*√((shape x)^2 + (4/(1-p)*(x-y))^2) + p*shape y := by
  let q := 1-p
  have hq : 0 < q := sub_pos.mpr hp'
  have hq' : q ≤ 1 := by dsimp [q]; linarith
  have hx0 := hy.trans hyx
  rcases hx0.eq_or_lt with he | hxp
  · have hy0 : y = 0 := by linarith
    simp [← he, hy0, shape]
  let z := q*x+p*y
  have hz : 0 < z := add_pos_of_pos_of_nonneg (mul_pos hq hxp) (mul_nonneg hp.le hy)
  have hz' : z ≤ x := by dsimp [z,q]; linarith only [mul_le_mul_of_nonneg_left hyx hp.le]
  have hz1 := hz'.trans hx
  have hu := one_root hz.le hz1
  have hr : root x ≤ root z :=
    sqrt_le_sqrt (sub_le_sub_left (log_le_log hz hz') 1)
  have hzR : 0 < z*root z := mul_pos hz (lt_of_lt_of_le zero_lt_one hu)
  have hzx : q*x ≤ z := le_add_of_nonneg_right (mul_nonneg hp.le hy)
  have ha : q*shape x ≤ z*root z := by
    unfold shape
    rw [← mul_assoc]
    exact mul_le_mul (by exact hzx) (by linarith only [hr]) (sub_nonneg.mpr (one_root hx0 hx)) hz.le
  have hh : q*(x-y) ≤ z*root z := by
    linarith only [mul_le_mul_of_nonneg_left hu hz.le,hzx,mul_nonneg hq.le hy]
  let C := q*√((shape x)^2 + (4/q*(x-y))^2)
  have hc : 0 ≤ C := mul_nonneg hq.le (sqrt_nonneg _)
  have he : C^2 = (q*shape x)^2 + (4*(x-y))^2 := by
    dsimp [C]
    rw [mul_pow, sq_sqrt (by positivity)]
    field_simp
  have hmain := cover_gap (mul_nonneg hq.le (shape_nonneg hx0 hx)) hc hp hp'.le
    hq hq' (sub_nonneg.mpr hyx) he ha hh
  have hg : z*root z * (shape z - q*shape x - p*shape y) ≤ p*q*(x-y)^2 := by
    have h1 := mul_le_mul_of_nonneg_left (tangent_error hz hz1 hx0 hx) hq.le
    have h2 := mul_le_mul_of_nonneg_left (tangent_error hz hz1 hy (hyx.trans hx)) hp.le
    unfold shape
    unfold z q at h1 h2 ⊢
    linarith only [h1,h2]
  change shape z ≤ C + p*shape y
  have := le_of_mul_le_mul_left (hg.trans hmain) hzR
  linarith only [this]

theorem rootProfile : Profile (fun x => x * (√(1 - Real.log x) - 1)) where
  zero := by simp
  one := by simp
  nonneg := fun _ hx => shape_nonneg hx.1 hx.2
  bit := root_bit

end
end RM.Iso
