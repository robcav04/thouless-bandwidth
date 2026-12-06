import HarperSquare.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare

lemma delta_abs (x t : ℝ) : delta |x| t = delta x t := by simp [delta, sq_abs]

lemma elliptic_integrand_continuous (x : ℝ) (hx : |x| < 1) :
    Continuous (fun t => (delta x t)⁻¹) := by
  apply Continuous.inv₀ (by unfold delta; fun_prop)
  intro t
  apply ne_of_gt
  apply Real.sqrt_pos.2
  have hs : Real.sin t ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
  have hx2 : x^2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 hx
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg x)]

/-- The reciprocal-modulus substitution, including its integrability assertion. -/
lemma elliptic_reciprocal_substitution (a : ℝ) (ha : 1 < a) :
    (∫ t in (0:ℝ)..Real.arcsin (1/a), (delta a t)⁻¹) = K (1/a)/a ∧
    IntervalIntegrable (fun t => (delta a t)⁻¹) volume 0 (Real.arcsin (1/a)) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1/a < 1 := (div_lt_one ha0).2 ha
  have haI : |1/a| < 1 := by rw [abs_of_pos (one_div_pos.2 ha0)]; exact ha1
  let f : ℝ → ℝ := fun t => Real.arcsin (Real.sin t/a)
  let f' : ℝ → ℝ := fun t => Real.cos t / (a * delta (1/a) t)
  have hs (t : ℝ) : |Real.sin t/a| < 1 := by
    rw [abs_div, abs_of_pos ha0, div_lt_one ha0]
    exact (Real.abs_sin_le_one t).trans_lt ha
  have hd : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have h := (Real.hasDerivAt_arcsin (ne_of_gt (abs_lt.1 (hs t)).1)
      (ne_of_lt (abs_lt.1 (hs t)).2)).comp t ((Real.hasDerivAt_sin t).div_const a)
    have he : (Real.sin t/a)^2 = (1/a)^2*Real.sin t^2 := by ring
    change HasDerivAt f _ t at h
    convert h using 1
    dsimp [f', delta]
    rw [he]
    ring
  have hpos : ∀ t ∈ Ioo (min 0 (Real.pi/2)) (max 0 (Real.pi/2)), 0 ≤ f' t := by
    intro t ht
    rw [min_eq_left Real.pi_div_two_pos.le, max_eq_right Real.pi_div_two_pos.le] at ht
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2.le⟩)
      (mul_nonneg ha0.le (Real.sqrt_nonneg _))
  have heq : ∀ t ∈ Ioo (0:ℝ) (Real.pi/2),
      ((fun u => (delta a u)⁻¹) ∘ f) t * f' t = (delta (1/a) t)⁻¹/a := by
    intro t ht
    have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
    have hsin := Real.sin_arcsin (abs_lt.1 (hs t)).1.le (abs_lt.1 (hs t)).2.le
    have hdel : delta a (f t) = Real.cos t := by
      dsimp [delta, f]
      rw [hsin]
      have hsq : 1 - a^2*(Real.sin t/a)^2 = Real.cos t^2 := by
        field_simp
        nlinarith [Real.sin_sq_add_cos_sq t]
      rw [hsq, Real.sqrt_sq hc.le]
    dsimp only [Function.comp_apply]
    rw [hdel]
    dsimp [f']
    field_simp
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ Real.pi/2 := by
    apply ae_iff.2
    simp
  have hi : IntervalIntegrable (fun t => ((fun u => (delta a u)⁻¹) ∘ f) t * f' t)
      volume 0 (Real.pi/2) := by
    apply ((elliptic_integrand_continuous _ haI).intervalIntegrable (μ := volume) 0 (Real.pi/2)).div_const a |>.congr_ae
    change ∀ᵐ t ∂volume.restrict (uIoc 0 (Real.pi/2)), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne] with t ht hmem
    rw [uIoc_of_le Real.pi_div_two_pos.le] at hmem
    exact (heq t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩).symm
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := f) (f' := f') (g := fun u => (delta a u)⁻¹)
    (by dsimp [f]; fun_prop) (fun t _ => hd t) hpos
  have hii := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := fun u => (delta a u)⁻¹) (by dsimp [f]; fun_prop) (fun t _ => hd t) hpos).1 hi
  have hf0 : f 0 = 0 := by simp [f]
  have hfp : f (Real.pi/2) = Real.arcsin (1/a) := by simp [f]
  rw [hf0, hfp] at hsub hii
  refine ⟨?_, hii⟩
  rw [← hsub]
  calc
    _ = ∫ t in (0:ℝ)..Real.pi/2, (delta (1/a) t)⁻¹/a := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hne] with t ht hmem
      rw [uIoc_of_le Real.pi_div_two_pos.le] at hmem
      exact heq t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    _ = K (1/a)/a := by rw [intervalIntegral.integral_div]; rfl

/-- Above the first zero the real square root, and hence its totalised inverse, vanishes. -/
lemma elliptic_integrand_zero_above (a : ℝ) (ha : 1 < a) (t : ℝ)
    (ht : Real.arcsin (1/a) ≤ t) (htp : t ≤ Real.pi/2) : (delta a t)⁻¹ = 0 := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1/a < 1 := (div_lt_one ha0).2 ha
  have hi : 0 ≤ Real.arcsin (1/a) := Real.arcsin_nonneg.2 (by positivity)
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.arcsin (1/a)) htp ht
  rw [Real.sin_arcsin (by linarith [one_div_pos.2 ha0]) ha1.le] at hs
  have hprod : 1 ≤ a * Real.sin t := by
    have hh := mul_le_mul_of_nonneg_left hs ha0.le
    rw [mul_one_div_cancel ha0.ne'] at hh
    exact hh
  have hz : 1-a^2*Real.sin t^2 ≤ 0 := by nlinarith [sq_nonneg (a*Real.sin t-1)]
  simp [delta, Real.sqrt_eq_zero'.2 hz]

lemma elliptic_reciprocal_integral (a : ℝ) (ha : 1 < a) :
    K a = K (1/a)/a ∧ IntervalIntegrable (fun t => (delta a t)⁻¹) volume 0 (Real.pi/2) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1/a < 1 := (div_lt_one ha0).2 ha
  have hc0 : 0 ≤ Real.arcsin (1/a) := Real.arcsin_nonneg.2 (by positivity)
  have hcp := (Real.arcsin_lt_pi_div_two).2 ha1
  have hz : IntervalIntegrable (fun t => (delta a t)⁻¹) volume (Real.arcsin (1/a)) (Real.pi/2) := by
    apply (intervalIntegrable_const (μ := volume) (a := Real.arcsin (1/a)) (b := Real.pi/2)
      (c := (0:ℝ))).congr
    intro t ht
    rw [uIoc_of_le hcp.le] at ht
    exact (elliptic_integrand_zero_above a ha t ht.1.le ht.2).symm
  obtain ⟨he, hi⟩ := elliptic_reciprocal_substitution a ha
  refine ⟨?_, hi.trans hz⟩
  unfold K
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hz, he]
  have he0 : (∫ t in Real.arcsin (1/a)..Real.pi/2, (delta a t)⁻¹) = 0 := by
    rw [← intervalIntegral.integral_zero (a := Real.arcsin (1/a)) (b := Real.pi/2)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hcp.le] at ht
    exact elliptic_integrand_zero_above a ha t ht.1 ht.2
  rw [he0, add_zero]
  rfl

lemma elliptic_clipping_redundant (x t : ℝ) :
    (if |x*Real.sin t| < 1 then (delta x t)⁻¹ else 0) = (delta x t)⁻¹ := by
  split_ifs with h
  · rfl
  have hs : 1 ≤ (x*Real.sin t)^2 := (one_le_sq_iff_one_le_abs _).2 (not_lt.1 h)
  have hz : 1-x^2*Real.sin t^2 ≤ 0 := by nlinarith
  simp [delta, Real.sqrt_eq_zero'.2 hz]

lemma elliptic_real_profile (x : ℝ) (hx : |x| ≠ 1) :
    (2/Real.pi)*K x = wholeProfile x := by
  rcases lt_or_gt_of_ne hx with hi | he
  · simp [wholeProfile, hi, M]
  · rw [wholeProfile, if_neg (not_lt.2 he.le), if_pos he]
    have hk := (elliptic_reciprocal_integral |x| he).1
    have hka : K |x| = K x := by simp [K, delta_abs]
    have hki : K (1/|x|) = K (1/x) := by
      have h : |1/x| = 1/|x| := by simp
      calc
        K (1/|x|) = K |1/x| := congrArg K h.symm
        _ = K (1/x) := by simp only [K, delta_abs]
    rw [hka, hki] at hk
    rw [hk, M]
    ring

def ellipticAbs (x t : ℝ) : ℝ := (Real.sqrt |1-x^2*Real.sin t^2|)⁻¹

/-- The other half of the absolute-value majorant uses a complementary-modulus substitution. -/
lemma elliptic_abs_outer_integrable (a : ℝ) (ha : 1 < a) :
    IntervalIntegrable (ellipticAbs a) volume (Real.arcsin (1/a)) (Real.pi/2) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1/a < 1 := (div_lt_one ha0).2 ha
  have hai : 0 < 1/a := by positivity
  let b := Real.sqrt (1-(1/a)^2)
  have hb2 : b^2 = 1-(1/a)^2 := Real.sq_sqrt (by nlinarith)
  have hb : 0 < b := Real.sqrt_pos.2 (by nlinarith)
  have hb1 : b < 1 := by nlinarith
  let f : ℝ → ℝ := fun t => Real.arccos (b*Real.cos t)
  let d : ℝ → ℝ := fun t => Real.sqrt (1-(b*Real.cos t)^2)
  let f' : ℝ → ℝ := fun t => b*Real.sin t/d t
  have hs (t : ℝ) : |b*Real.cos t| < 1 := by
    rw [abs_mul, abs_of_pos hb]
    exact (mul_le_of_le_one_right hb.le (Real.abs_cos_le_one t)).trans_lt hb1
  have hdpos (t : ℝ) : 0 < d t := by
    apply Real.sqrt_pos.2
    have hh := (sq_lt_one_iff_abs_lt_one _).2 (hs t)
    linarith
  have hder : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have hh := (Real.hasDerivAt_arccos (ne_of_gt (abs_lt.1 (hs t)).1)
      (ne_of_lt (abs_lt.1 (hs t)).2)).comp t ((Real.hasDerivAt_cos t).const_mul b)
    change HasDerivAt f _ t at hh
    convert hh using 1
    dsimp [f', d]
    ring
  have hnonneg : ∀ t ∈ Ioo (min 0 (Real.pi/2)) (max 0 (Real.pi/2)), 0 ≤ f' t := by
    intro t ht
    rw [min_eq_left Real.pi_div_two_pos.le, max_eq_right Real.pi_div_two_pos.le] at ht
    exact div_nonneg (mul_nonneg hb.le (Real.sin_nonneg_of_mem_Icc ⟨ht.1.le,
      by linarith [ht.2, Real.pi_pos]⟩)) (hdpos t).le
  have heq : ∀ t ∈ Ioo (0:ℝ) (Real.pi/2),
      (ellipticAbs a ∘ f) t*f' t = (d t)⁻¹/a := by
    intro t ht
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1
      (by linarith [ht.2, Real.pi_pos])
    have hcos := Real.cos_arccos (abs_lt.1 (hs t)).1.le (abs_lt.1 (hs t)).2.le
    have hsq : 1-a^2*Real.sin (f t)^2 = -(a*b*Real.sin t)^2 := by
      have hsquare := Real.sin_sq_add_cos_sq (f t)
      change Real.cos (f t) = b*Real.cos t at hcos
      rw [hcos] at hsquare
      have haeq : a^2*b^2 = a^2-1 := by rw [hb2]; field_simp <;> ring
      nlinarith [Real.sin_sq_add_cos_sq t]
    have habs : ellipticAbs a (f t) = (a*b*Real.sin t)⁻¹ := by
      dsimp [ellipticAbs]
      rw [hsq, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]
    dsimp only [Function.comp_apply]
    rw [habs]
    dsimp [f']
    field_simp
  have hcont : Continuous (fun t => (d t)⁻¹/a) := by
    apply Continuous.div_const
    exact Continuous.inv₀ (by dsimp [d]; fun_prop) (fun t => (hdpos t).ne')
  have hi : IntervalIntegrable (fun t => (ellipticAbs a ∘ f) t*f' t) volume 0 (Real.pi/2) := by
    apply (hcont.intervalIntegrable (μ := volume) 0 (Real.pi/2)).congr_ae
    change ∀ᵐ t ∂volume.restrict (uIoc 0 (Real.pi/2)), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ Real.pi/2 := by apply ae_iff.2; simp
    filter_upwards [hne] with t ht hmem
    rw [uIoc_of_le Real.pi_div_two_pos.le] at hmem
    exact (heq t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩).symm
  have hh := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := ellipticAbs a) (by dsimp [f]; fun_prop) (fun t _ => hder t) hnonneg).1 hi
  have hf0 : f 0 = Real.arcsin (1/a) := by
    dsimp [f, b]
    rw [Real.cos_zero, mul_one, ← Real.cos_arcsin]
    exact Real.arccos_cos (Real.arcsin_nonneg.2 hai.le)
      (by linarith [Real.arcsin_le_pi_div_two (1/a), Real.pi_pos])
  have hfp : f (Real.pi/2) = Real.pi/2 := by simp [f]
  rwa [hf0, hfp] at hh

lemma elliptic_abs_integrable (x : ℝ) (hx : |x| ≠ 1) :
    IntervalIntegrable (ellipticAbs x) volume 0 (Real.pi/2) := by
  have heven : ellipticAbs |x| = ellipticAbs x := by funext t; simp [ellipticAbs, sq_abs]
  rw [← heven]
  rcases lt_or_gt_of_ne hx with hi | he
  · have heq : ellipticAbs |x| = fun t => (delta |x| t)⁻¹ := by
      funext t
      have hs := (sq_lt_one_iff_abs_lt_one |x|).2 (by simpa using hi)
      have ht : Real.sin t^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
      dsimp [ellipticAbs, delta]
      rw [abs_of_nonneg (by nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg |x|)])]
    rw [heq]
    exact (elliptic_integrand_continuous |x| (by simpa using hi)).intervalIntegrable 0 (Real.pi/2)
  · have ha0 : 0 < |x| := by linarith
    have hai : 1/|x| < 1 := (div_lt_one ha0).2 he
    have hc0 : 0 ≤ Real.arcsin (1/|x|) := Real.arcsin_nonneg.2 (by positivity)
    have hcp := (Real.arcsin_lt_pi_div_two).2 hai
    have hi := (elliptic_reciprocal_substitution |x| he).2
    have heq : ∀ t ∈ uIoc (0:ℝ) (Real.arcsin (1/|x|)),
        (delta |x| t)⁻¹ = ellipticAbs |x| t := by
      intro t ht
      rw [uIoc_of_le hc0] at ht
      have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [ht.1, Real.pi_pos] : -(Real.pi/2) ≤ t) hcp.le ht.2
      rw [Real.sin_arcsin (by linarith [one_div_pos.2 ha0]) hai.le] at hs
      have hsn := Real.sin_nonneg_of_mem_Icc ⟨ht.1.le, by linarith [ht.2, hcp, Real.pi_pos]⟩
      have hh : |x| * Real.sin t ≤ 1 := by
        have hh := (le_div_iff₀ ha0).1 hs
        simpa [mul_comm] using hh
      dsimp [delta, ellipticAbs]
      have hh2 : (|x| * Real.sin t)^2 ≤ 1 := by
        nlinarith [mul_nonneg (abs_nonneg x) hsn]
      rw [abs_of_nonneg (by nlinarith : 0 ≤ 1-|x|^2*Real.sin t^2)]
    exact (hi.congr heq).trans (elliptic_abs_outer_integrable |x| he)

lemma complex_sqrt_norm (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  calc
    _ = ‖z‖ ^ ((2:ℝ)⁻¹) := Complex.norm_cpow_inv_nat z 2
    _ = _ := by rw [Real.sqrt_eq_rpow]; norm_num

lemma complex_inv_sqrt_re (z : ℂ) :
    ((Complex.sqrt z)⁻¹).re = Real.sqrt ((‖z‖+z.re)/2) / ‖z‖ := by
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, complex_sqrt_norm,
    Real.sq_sqrt (norm_nonneg _)]
  rw [Complex.sqrt, Complex.cpow_inv_two_re]

lemma complex_inv_sqrt_re_continuous (z : ℂ) (hz : z ≠ 0) :
    ContinuousAt (fun z : ℂ => ((Complex.sqrt z)⁻¹).re) z := by
  simp only [complex_inv_sqrt_re]
  exact ((continuous_norm.add Complex.continuous_re).div_const 2).sqrt.continuousAt.div
    continuous_norm.continuousAt (norm_ne_zero_iff.2 hz)

lemma complex_inv_sqrt_re_real (r : ℝ) :
    ((Complex.sqrt (r:ℂ))⁻¹).re = (Real.sqrt r)⁻¹ := by
  by_cases hr : 0 ≤ r
  · rw [Complex.sqrt_of_nonneg (by exact_mod_cast hr)]
    simp
  · rw [complex_inv_sqrt_re]
    simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    rw [abs_of_neg (lt_of_not_ge hr)]
    simp [Real.sqrt_eq_zero'.2 (le_of_not_ge hr)]

lemma complex_sqrt_measurable : Measurable Complex.sqrt := by
  have heq : Complex.sqrt = fun z : ℂ =>
      (Real.sqrt ((‖z‖+z.re)/2):ℂ) +
      (if 0 ≤ z.im then (1:ℂ) else -1) * (Real.sqrt ((‖z‖-z.re)/2):ℂ) * Complex.I := by
    funext z
    exact Complex.sqrt_eq_real_add_ite
  rw [heq]
  have hsign : Measurable (fun z : ℂ => if 0 ≤ z.im then (1:ℂ) else -1) :=
    Measurable.ite (measurableSet_le measurable_const Complex.measurable_im)
      measurable_const measurable_const
  fun_prop

def ellipticDiscriminant (x y t : ℝ) : ℂ :=
  1-((x:ℂ)+Complex.I*y)^2*(Real.sin t:ℂ)^2

lemma elliptic_discriminant_bound (x y t : ℝ) :
    |1-x^2*Real.sin t^2| ≤ ‖ellipticDiscriminant x y t‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1
  rw [sq_abs, Complex.sq_norm]
  have he : Complex.normSq (ellipticDiscriminant x y t) - (1-x^2*Real.sin t^2)^2 =
      y^2*Real.sin t^2*(2+2*x^2*Real.sin t^2+y^2*Real.sin t^2) := by
    simp only [ellipticDiscriminant, Complex.normSq_apply, pow_two, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_add, add_zero, one_mul]
    ring
  have hp : 0 ≤ y^2*Real.sin t^2*(2+2*x^2*Real.sin t^2+y^2*Real.sin t^2) := by positivity
  linarith

lemma elliptic_complex_majorant (x y t : ℝ) (ht : 1-x^2*Real.sin t^2 ≠ 0) :
    ‖(Complex.sqrt (ellipticDiscriminant x y t))⁻¹‖ ≤ ellipticAbs x t := by
  rw [norm_inv, complex_sqrt_norm]
  apply inv_anti₀ (Real.sqrt_pos.2 (abs_pos.2 ht))
  exact Real.sqrt_le_sqrt (elliptic_discriminant_bound x y t)

lemma elliptic_discriminant_ae_nonzero (x : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (Real.pi/2)), 1-x^2*Real.sin t^2 ≠ 0 := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ Real.arcsin (1/|x|) := by apply ae_iff.2; simp
  filter_upwards [hne] with t ht hmem hz
  have hsn : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨hmem.1.le,
    by linarith [hmem.2, Real.pi_pos]⟩
  have hp : |x| * Real.sin t = 1 := by
    have hh : (|x| * Real.sin t)^2 = 1 := by nlinarith [sq_abs x]
    nlinarith [mul_nonneg (abs_nonneg x) hsn]
  have hx0 : |x| ≠ 0 := by intro h; simp [h] at hp
  have hs : Real.sin t = 1/|x| := by apply (eq_div_iff hx0).2; linarith
  apply ht
  rw [← hs, Real.arcsin_sin (by linarith [hmem.1, Real.pi_pos]) hmem.2]

/-- Dominated convergence for the real part of the complex elliptic integral. -/
lemma elliptic_complex_real_limit (x : ℝ) (hx : |x| ≠ 1) :
    Tendsto (fun y : ℝ =>
      (∫ t in (0:ℝ)..Real.pi/2, (Complex.sqrt (ellipticDiscriminant x y t))⁻¹).re)
      (𝓝 (0:ℝ)) (𝓝 (K x)) := by
  let μ := volume.restrict (Ioc (0:ℝ) (Real.pi/2))
  let F : ℝ → ℝ → ℂ := fun y t => (Complex.sqrt (ellipticDiscriminant x y t))⁻¹
  have hm : ∀ y, AEStronglyMeasurable (F y) μ := by
    intro y
    exact ((complex_sqrt_measurable.comp (show Measurable (ellipticDiscriminant x y) from
      by unfold ellipticDiscriminant; fun_prop)).inv).stronglyMeasurable.aestronglyMeasurable
  have hb : ∀ y, ∀ᵐ t ∂μ, ‖F y t‖ ≤ ellipticAbs x t := by
    intro y
    filter_upwards [elliptic_discriminant_ae_nonzero x] with t ht
    exact elliptic_complex_majorant x y t ht
  have hi : Integrable (ellipticAbs x) μ := (elliptic_abs_integrable x hx).1
  have hfint : ∀ y, Integrable (F y) μ := fun y => hi.mono' (hm y) (hb y)
  have hl : ∀ᵐ t ∂μ, Tendsto (fun y => (F y t).re) (𝓝 (0:ℝ)) (𝓝 ((delta x t)⁻¹)) := by
    filter_upwards [elliptic_discriminant_ae_nonzero x] with t ht
    have hz : ellipticDiscriminant x 0 t = ((1-x^2*Real.sin t^2:ℝ):ℂ) := by
      simp [ellipticDiscriminant]
    have hc := (complex_inv_sqrt_re_continuous (ellipticDiscriminant x 0 t)
      (by rw [hz]; exact_mod_cast ht)).tendsto.comp
      (show Tendsto (fun y => ellipticDiscriminant x y t) (𝓝 (0:ℝ))
        (𝓝 (ellipticDiscriminant x 0 t)) from
        (show Continuous (fun y => ellipticDiscriminant x y t) from
          by unfold ellipticDiscriminant; fun_prop).continuousAt)
    simpa only [Function.comp_def, F, hz, complex_inv_sqrt_re_real, delta] using hc
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (ellipticAbs x)
    (Eventually.of_forall (fun y => Complex.continuous_re.comp_aestronglyMeasurable (hm y)))
    (Eventually.of_forall (fun y => (hb y).mono fun t ht =>
      (Complex.abs_re_le_norm (F y t)).trans ht)) hi hl
  have heq (y : ℝ) : (∫ t in (0:ℝ)..Real.pi/2, F y t).re = ∫ t, (F y t).re ∂μ := by
    rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
    exact (integral_re (hfint y)).symm
  simpa only [← heq, K, intervalIntegral.integral_of_le Real.pi_div_two_pos.le, μ, F] using hlim

end HarperSquare
