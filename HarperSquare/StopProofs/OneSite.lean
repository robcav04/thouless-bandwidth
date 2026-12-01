import HarperSquare.StopProofs.TickDet
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open scoped Topology
open Matrix Polynomial Set MeasureTheory
namespace HarperSquare.StopProofs

lemma one_site_trace (f : Flux) (hq : f.q=1) (a b k : ℝ) :
    (tick f a b k).trace = (Real.sin k*(Real.cos a+Real.cos b):ℝ) := by
  rcases f with ⟨p,q,hpos,hred,hlt⟩
  dsimp at hq
  subst q
  have hp : p=0 := by omega
  subst p
  have hs : Real.sin k = 2*Real.sin (k/2)*Real.cos (k/2) := by
    have h := Real.sin_two_mul (k/2)
    convert h using 1 <;> congr 1 <;> ring
  apply Complex.ext <;>
    simp [tick, pulse, swap, trace, Matrix.diag, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_one,
      blockU, blockV, frequency, Complex.exp_mul_I, phase, hs] <;> ring

lemma tied_trace (f : Flux) (hq : f.q=1) (k x : ℝ) (hx : x ∈ band) :
    (tiedTick f k (4*x)).trace = (2*x*Real.sin k:ℝ) := by
  rw [tiedTick, one_site_trace f hq]
  simp only [hq, Nat.cast_one, div_one, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ)≠0),
    Real.cos_arccos hx.1.le hx.2.le]
  push_cast
  ring

lemma one_site_charpoly (f : Flux) (hq : f.q=1) (k x : ℝ) (hx : x ∈ band) :
    (tiedTick f k (4*x)).charpoly = X^2-C ((2*x*Real.sin k:ℝ):ℂ)*X+1 := by
  rw [Matrix.charpoly_of_card_eq_two _ (by simp [hq]), tied_trace f hq k x hx]
  simp [tiedTick, tick_det]

lemma one_site_D (f : Flux) (hq : f.q=1) (u z : ℂ) :
    D f u z = r u*(z+z⁻¹) := by
  simp [D, transfer, hq, ordered, Matrix.trace, Matrix.diag, Frow, rowOver,
    Fin.sum_univ_two, r, div_eq_mul_inv]
  ring

lemma one_site_root_unit (f : Flux) (hq : f.q=1) (k x : ℝ) (hx : x ∈ band)
    (z : ℂ) (hr : (tiedTick f k (4*x)).charpoly.eval z=0) : ‖z‖=1 := by
  rw [one_site_charpoly f hq k x hx] at hr
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hr
  have hre := congrArg Complex.re hr
  have him := congrArg Complex.im hr
  simp [Complex.mul_re, Complex.mul_im, pow_two, Complex.sin_ofReal_re] at hre him
  have hc : (x*Real.sin k)^2<1 := by
    have hx2 : x^2<1 := (sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)
    have hs : Real.sin k^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq k, sq_nonneg (Real.cos k)]
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg x)]
  have hz : z.im≠0 := by
    intro hz
    rw [hz] at hre
    nlinarith [sq_nonneg (z.re-x*Real.sin k)]
  have he : z.re=x*Real.sin k := by
    have hprod : (z.re-x*Real.sin k)*z.im=0 := by nlinarith [him]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hz)
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply] at hn
  rw [he] at hre hn
  have hs : ‖z‖^2=1 := by nlinarith [hre]
  nlinarith [norm_nonneg z]

lemma one_site_Dtheta (f : Flux) (hq : f.q=1) (u z : ℂ) (hz : z ≠ 0) :
    Dtheta f u z = Complex.I*r u*(z-z⁻¹) := by
  have he : D f u = fun z => r u*(z+z⁻¹) := funext fun z => one_site_D f hq u z
  have hd := ((hasDerivAt_id z).add ((hasDerivAt_id z).inv hz)).const_mul (r u)
  change HasDerivAt (fun y : ℂ => r u*(y+y⁻¹)) (r u*(1 + -1/z^2)) z at hd
  rw [Dtheta, he, hd.deriv]
  field_simp
  <;> ring

lemma delta_positive (x k : ℝ) (hx : x ∈ band) : 0 < delta x k := by
  apply Real.sqrt_pos.mpr
  have hx2 : x^2<1 := (sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)
  have hs : Real.sin k^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq k, sq_nonneg (Real.cos k)]
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg x)]

lemma rapidity_r (k : ℝ) (hk : Real.sin k ≠ 0) :
    r (rapidity k) = ((2/Real.sin k:ℝ):ℂ) := by
  have hs : Real.sin (k/2) ≠ 0 := by
    intro h
    apply hk
    rw [show k=k/2+k/2 by ring, Real.sin_add, h]
    ring
  have hc : Real.cos (k/2) ≠ 0 := by
    intro h
    apply hk
    rw [show k=k/2+k/2 by ring, Real.sin_add, h]
    ring
  have he : rapidity k+(rapidity k)⁻¹=2/Real.sin k := by
    unfold rapidity
    rw [show k=2*(k/2) by ring, Real.sin_two_mul]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (k/2)]
  simpa [r] using congrArg Complex.ofReal he

lemma one_site_elapsed (f : Flux) (hq : f.q=1) (k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : ‖z‖=1) : elapsedSlope f k z = (z.im)⁻¹ := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hi : z⁻¹=star z := Complex.inv_eq_conj hz
  have hd : Dtheta f (rapidity k) z = (-4*z.im/Real.sin k:ℝ) := by
    rw [one_site_Dtheta f hq _ z hz0, hi, rapidity_r k hk]
    apply Complex.ext <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring
  simp only [elapsedSlope, phaseSlope, hq, Nat.cast_one, mul_one, hd,
    one_div, ← Complex.ofReal_inv, Complex.ofReal_re]
  by_cases him : z.im=0
  · simp [him]
  · field_simp

lemma one_site_root_coordinates (f : Flux) (hq : f.q=1) (k x : ℝ) (hx : x ∈ band)
    (z : ℂ) (hz : ‖z‖=1) (hr : (tiedTick f k (4*x)).charpoly.eval z=0) :
    z.re=x*Real.sin k ∧ z.im^2=1-x^2*Real.sin k^2 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have he : z+z⁻¹=(2*x*Real.sin k:ℝ) := by
    rw [one_site_charpoly f hq k x hx] at hr
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hr
    field_simp
    linear_combination hr
  rw [Complex.inv_eq_conj hz] at he
  have hre : z.re=x*Real.sin k := by
    have h := congrArg Complex.re he
    simp [Complex.sin_ofReal_re] at h
    linarith
  refine ⟨hre, ?_⟩
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply] at hn
  rw [hz] at hn
  rw [hre] at hn
  nlinarith

lemma delta_continuous (x : ℝ) (hx : x ∈ band) : Continuous (fun k => (delta x k)⁻¹) := by
  apply Continuous.inv₀ (by unfold delta; fun_prop)
  intro k
  exact (delta_positive x k hx).ne'

/-- §3.1 and Example 3.3: reflection and π-periodicity turn the
defining quarter-period K integral into the full-turn elapsed time 4K. -/
lemma one_site_period (x : ℝ) (hx : x ∈ band) :
    (∫ k in (0:ℝ)..2*Real.pi, (delta x k)⁻¹) = squarePeriod x := by
  let F : ℝ → ℝ := fun k => (delta x k)⁻¹
  have hc : Continuous F := delta_continuous x hx
  have hp : Function.Periodic F Real.pi := by
    intro k
    simp [F, delta, Real.sin_add_pi]
  have he : (∫ k in (0:ℝ)..Real.pi, F k) = 2*K x := by
    have href : (∫ k in Real.pi/2..Real.pi, F k) = K x := by
      have h := intervalIntegral.integral_comp_sub_mul F (by norm_num : (1:ℝ) ≠ 0) Real.pi
        (a := (0:ℝ)) (b := Real.pi/2)
      simpa [F, delta, Real.sin_pi_sub, K, show Real.pi-Real.pi/2=Real.pi/2 by ring] using h.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (Real.pi/2)) (hc.intervalIntegrable (Real.pi/2) Real.pi), href]
    change K x+K x=2*K x
    ring
  have h := hp.intervalIntegral_add_zsmul_eq 2 0 (fun a b => hc.intervalIntegrable a b)
  simp only [zero_add, zsmul_eq_mul, Int.cast_ofNat, he] at h
  change (∫ k in (0:ℝ)..2*Real.pi, (delta x k)⁻¹)=4*K x
  convert h using 1 <;> ring

end HarperSquare.StopProofs
