import HarperSquare.ProveSiteRes.Edges
import HarperSquare.ProveSiteRes.FreeAtoms
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.ProveSiteRes

theorem real_complex_map : algebraMap ℝ ℂ = Complex.ofRealHom := by
  ext x
  rfl

theorem cauchy_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (z : ℂ) (hz : z.im ≠ 0) :
    Integrable (fun s : ℝ => (z-s)⁻¹) μ := by
  refine (integrable_const (|z.im|⁻¹)).mono' (by fun_prop) ?_
  filter_upwards with s
  have hn : |z.im| ≤ ‖z-(s:ℂ)‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      Complex.abs_im_le_norm (z-(s:ℂ))
  rw [norm_inv]
  exact inv_anti₀ (abs_pos.mpr hz) hn

/-- Appendix A.1, Step 3: the free-square site law is atomless at the centre. -/
theorem square_centre_no_atom : squareSiteLaw {0} = 0 := by
  exact free_no_atoms 0

theorem square_green_density (z : ℂ) : squareSiteGreen z =
    ∫ s : ℝ, (squareSiteDensity s:ℂ)*(z-s)⁻¹ := by
  rw [squareSiteGreen, (show squareSiteLaw = densityMeasure squareSiteDensity from free_density_measure), densityMeasure,
    integral_withDensity_eq_integral_toReal_smul site_density_measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with s
  rw [ENNReal.toReal_ofReal (site_density_nonnegative s), Complex.real_smul]

/-- Appendix A.1, Step 3, last paragraph: spectral symmetry makes the
vertical free-square resolvent purely imaginary, at every height. -/
theorem square_green_centre_real (y : ℝ) : (squareSiteGreen (Complex.I*y)).re = 0 := by
  have hc := free_green_reflection (Complex.I*y)
  have he : -conj (Complex.I*y) = Complex.I*y := by simp
  rw [he] at hc
  have hr := congrArg Complex.re hc
  simp only [Complex.conj_re, Complex.neg_re] at hr
  change (freeGreen (Complex.I*y)).re = 0
  linarith

/-- The two polynomial remainders used in Appendix A.1's central argument:
P(e+z)=az+z²R(z) and P'(e+z)=a+zS(z), with R and S polynomials. -/
theorem polynomial_central_factors (p : ℂ[X]) (e a : ℂ)
    (hp : p.eval e = 0) (ha : p.derivative.eval e = a) :
    ∃ R S : ℂ[X], ∀ z : ℂ,
      p.eval (e+z) = a*z+z^2*R.eval z ∧
      p.derivative.eval (e+z) = a+z*S.eval z := by
  let q := Polynomial.taylor e p
  let r := Polynomial.taylor e p.derivative
  have hq0 : q.coeff 0 = 0 := by simpa only [q, Polynomial.taylor_coeff_zero] using hp
  have hq1 : q.divX.coeff 0 = a := by
    simpa only [q, Polynomial.coeff_divX, zero_add, Polynomial.taylor_coeff_one] using ha
  have hr0 : r.coeff 0 = a := by simpa only [r, Polynomial.taylor_coeff_zero] using ha
  refine ⟨q.divX.divX, r.divX, ?_⟩
  intro z
  have hqe : q.eval z = p.eval (e+z) := by
    dsimp [q]
    rw [Polynomial.taylor_eval, add_comm z e]
  have hre : r.eval z = p.derivative.eval (e+z) := by
    dsimp [r]
    rw [Polynomial.taylor_eval, add_comm z e]
  have h0 := congrArg (fun f : ℂ[X] => f.eval z) (Polynomial.X_mul_divX_add q)
  have h1 := congrArg (fun f : ℂ[X] => f.eval z) (Polynomial.X_mul_divX_add q.divX)
  have h2 := congrArg (fun f : ℂ[X] => f.eval z) (Polynomial.X_mul_divX_add r)
  simp only [eval_add, eval_mul, eval_X, eval_C, hq0, hq1, hr0, add_zero, hqe, hre] at h0 h1 h2
  constructor
  · linear_combination -h0-z*h1
  · linear_combination -h2

def centralLinear (a y : ℝ) : ℂ := Complex.I*(a*y:ℝ)
def centralArgument (a : ℝ) (R : ℝ → ℂ) (y : ℝ) : ℂ :=
  centralLinear a y+(Complex.I*y)^2*R y
def centralMultiplier (a : ℝ) (S : ℝ → ℂ) (y : ℝ) : ℂ :=
  (a:ℂ)+Complex.I*y*S y
def centralDifference (a : ℝ) (R S : ℝ → ℂ) (y s : ℝ) : ℂ :=
  centralMultiplier a S y/(centralArgument a R y-s) - (a:ℂ)/(centralLinear a y-s)

/-- A.1, last paragraph: the O(y²) argument shift and O(y) multiplier
remainder have a common integrable bound, because both imaginary distances
from the real axis are bounded below by a positive multiple of y. -/
theorem central_curve_control (a : ℝ) (ha : a ≠ 0) (R S : ℝ → ℂ)
    (hR : Continuous R) (hS : Continuous S) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y : ℝ in 𝓝[>] 0,
      0 < y ∧ |a| *y/2 ≤ |(centralArgument a R y).im| ∧
      ∀ s : ℝ, ‖centralDifference a R S y s‖ ≤ 4*B/|a| := by
  let B := ‖R 0‖+‖S 0‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < |a| := abs_pos.mpr ha
  have hr : ∀ᶠ y : ℝ in 𝓝[>] 0, ‖R y‖ ≤ B := by
    have hlim := (hR.norm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [hlim.eventually (gt_mem_nhds (show ‖R 0‖ < B by dsimp [B]; linarith [norm_nonneg (S 0)]))] with y hy
    exact hy.le
  have hs : ∀ᶠ y : ℝ in 𝓝[>] 0, ‖S y‖ ≤ B := by
    have hlim := (hS.norm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [hlim.eventually (gt_mem_nhds (show ‖S 0‖ < B by dsimp [B]; linarith [norm_nonneg (R 0)]))] with y hy
    exact hy.le
  refine ⟨B,hB,?_⟩
  filter_upwards [hr,hs,Ioo_mem_nhdsGT (show (0:ℝ) < |a| /(2*B) by positivity)] with y hry hsy hy
  have hy0 : 0 < y := hy.1
  have hsmall : B*y ≤ |a| /2 := by
    have h := (lt_div_iff₀ (show (0:ℝ)<2*B by positivity)).mp hy.2
    nlinarith
  have hshift : ‖centralArgument a R y-centralLinear a y‖ ≤ B*y^2 := by
    rw [centralArgument, add_sub_cancel_left, norm_mul, norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    nlinarith [mul_le_mul_of_nonneg_left hry (sq_nonneg y)]
  have hmult : ‖centralMultiplier a S y-(a:ℂ)‖ ≤ B*y := by
    rw [centralMultiplier, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    nlinarith [mul_le_mul_of_nonneg_left hsy hy0.le]
  have hwim : |(centralLinear a y).im| = |a| *y := by
    simp only [centralLinear, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
      abs_mul, abs_of_pos hy0]
  have himdiff : |(centralLinear a y).im-(centralArgument a R y).im| ≤ B*y^2 := by
    rw [abs_sub_comm]
    exact (Complex.abs_im_le_norm (centralArgument a R y-centralLinear a y)).trans hshift
  have htri : |a| *y ≤ |(centralArgument a R y).im| +B*y^2 := by
    rw [← hwim]
    calc
      _ = |(centralArgument a R y).im+((centralLinear a y).im-(centralArgument a R y).im)| := by congr 1; ring
      _ ≤ |(centralArgument a R y).im| +|(centralLinear a y).im-(centralArgument a R y).im| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl himdiff
  have him : |a| *y/2 ≤ |(centralArgument a R y).im| := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall hy0.le]
  refine ⟨hy0,him,?_⟩
  intro s
  have hz : |a| *y/2 ≤ ‖centralArgument a R y-(s:ℂ)‖ :=
    him.trans (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
      Complex.abs_im_le_norm (centralArgument a R y-(s:ℂ)))
  have hw : |a| *y ≤ ‖centralLinear a y-(s:ℂ)‖ := by
    rw [← hwim]
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
      Complex.abs_im_le_norm (centralLinear a y-(s:ℂ))
  have hz0 : centralArgument a R y-(s:ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hz)
  have hw0 : centralLinear a y-(s:ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hw)
  have he : centralDifference a R S y s =
      (centralMultiplier a S y-(a:ℂ))/(centralArgument a R y-s) +
      (a:ℂ)*(centralLinear a y-centralArgument a R y)/
        ((centralArgument a R y-s)*(centralLinear a y-s)) := by
    unfold centralDifference
    field_simp [hz0,hw0]
    ring
  rw [he]
  calc
    _ ≤ ‖(centralMultiplier a S y-(a:ℂ))/(centralArgument a R y-s)‖+
        ‖(a:ℂ)*(centralLinear a y-centralArgument a R y)/
          ((centralArgument a R y-s)*(centralLinear a y-s))‖ := norm_add_le _ _
    _ = ‖centralMultiplier a S y-(a:ℂ)‖/‖centralArgument a R y-s‖+
        |a| *‖centralArgument a R y-centralLinear a y‖/
          (‖centralArgument a R y-s‖*‖centralLinear a y-s‖) := by
      simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev]
    _ ≤ (B*y)/(|a| *y/2)+(|a| *(B*y^2))/((|a| *y/2)*(|a| *y)) := by
      apply add_le_add
      · exact div_le_div₀ (by positivity) hmult (by positivity) hz
      · exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hshift hA.le) (by positivity)
          (mul_le_mul hz hw (by positivity) (norm_nonneg _))
    _ = 4*B/|a| := by field_simp [hA.ne',hy0.ne']; ring

/-- A.1's dominated-convergence step. At every s≠0 the difference
vanishes; the centre singleton has zero mass. -/
theorem central_cauchy_comparison (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h0 : μ {0} = 0) (a : ℝ) (ha : a ≠ 0) (R S : ℝ → ℂ)
    (hR : Continuous R) (hS : Continuous S) :
    (∀ᶠ y : ℝ in 𝓝[>] 0, (centralArgument a R y).im ≠ 0) ∧
    Tendsto (fun y : ℝ => ∫ s : ℝ, centralDifference a R S y s ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB,hbound⟩ := central_curve_control a ha R S hR hS
  constructor
  · filter_upwards [hbound] with y hy
    have hA := abs_pos.mpr ha
    have hy0 := hy.1
    exact abs_pos.mp (lt_of_lt_of_le (by positivity) hy.2.1)
  · have hmeas : ∀ᶠ y : ℝ in 𝓝[>] 0,
        AEStronglyMeasurable (centralDifference a R S y) μ := by
      filter_upwards with y
      exact (by unfold centralDifference; fun_prop : Measurable (centralDifference a R S y)).aestronglyMeasurable
    have h0ae : ∀ᵐ s : ℝ ∂μ, s ≠ 0 := by rw [ae_iff]; simpa using h0
    have hlim : ∀ᵐ s : ℝ ∂μ,
        Tendsto (fun y : ℝ => centralDifference a R S y s) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
      filter_upwards [h0ae] with s hs
      have hsc : (0:ℂ)-(s:ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hs.symm)
      have hp : Continuous (centralArgument a R) := by unfold centralArgument centralLinear; fun_prop
      have hq : Continuous (centralMultiplier a S) := by unfold centralMultiplier; fun_prop
      have hw : Continuous (centralLinear a) := by unfold centralLinear; fun_prop
      have hc : ContinuousAt (fun y : ℝ => centralDifference a R S y s) 0 :=
        (hq.continuousAt.div (hp.continuousAt.sub continuousAt_const)
          (by simpa [centralArgument,centralLinear] using hsc)).sub
        (continuousAt_const.div (hw.continuousAt.sub continuousAt_const)
          (by simpa [centralLinear] using hsc))
      simpa only [centralDifference,centralArgument,centralMultiplier,centralLinear,
        Complex.ofReal_zero,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,add_zero,
        zero_add,sub_self] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (fun _ : ℝ => 4*B/|a|) hmeas
      (hbound.mono (fun y hy => Eventually.of_forall hy.2.2)) (integrable_const _) hlim
    simpa only [integral_zero] using ht

theorem central_real_limit (a : ℝ) (ha : a ≠ 0) (R S : ℝ → ℂ)
    (hR : Continuous R) (hS : Continuous S) :
    Tendsto (fun y : ℝ => (centralMultiplier a S y*
      squareSiteGreen (centralArgument a R y)).re) (𝓝[>] 0) (𝓝 0) := by
  haveI : IsProbabilityMeasure squareSiteLaw := free_probability
  obtain ⟨hnonreal,hlim⟩ := central_cauchy_comparison squareSiteLaw square_centre_no_atom a ha R S hR hS
  have hint : ∀ᶠ y : ℝ in 𝓝[>] 0,
      (∫ s : ℝ, centralDifference a R S y s ∂squareSiteLaw) =
        centralMultiplier a S y*squareSiteGreen (centralArgument a R y) -
          (a:ℂ)*squareSiteGreen (centralLinear a y) := by
    filter_upwards [hnonreal,self_mem_nhdsWithin] with y hy hy0
    have hw : (centralLinear a y).im ≠ 0 := by
      simp only [centralLinear,Complex.mul_im,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,Complex.ofReal_re,zero_mul,one_mul,zero_add]
      exact mul_ne_zero ha (ne_of_gt hy0)
    have hzint := (cauchy_integrable squareSiteLaw _ hy).const_mul (centralMultiplier a S y)
    have hwint := (cauchy_integrable squareSiteLaw _ hw).const_mul (a:ℂ)
    unfold centralDifference
    simp only [div_eq_mul_inv]
    rw [integral_sub hzint hwint, integral_const_mul, integral_const_mul]
    rfl
  have hd := hlim.congr' hint
  have hr := Complex.continuous_re.tendsto (0:ℂ) |>.comp hd
  have hzero (y : ℝ) : ((a:ℂ)*squareSiteGreen (centralLinear a y)).re = 0 := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,centralLinear,square_green_centre_real,mul_zero]
  simpa only [Function.comp_def,Complex.sub_re,Complex.zero_re,hzero,sub_zero] using hr

/-- Appendix A.1, last paragraph: the polynomial Taylor remainders meet
the atomless Cauchy-transform estimate, including the derivative multiplier. -/
theorem central_polynomial_real_limit (p : ℂ[X]) (E a : ℝ)
    (hp : p.eval (E:ℂ) = 0) (hder : p.derivative.eval (E:ℂ) = (a:ℂ)) (ha : a ≠ 0) :
    Tendsto (fun y : ℝ => (p.derivative.eval ((E:ℂ)+Complex.I*y)*
      squareSiteGreen (p.eval ((E:ℂ)+Complex.I*y))).re) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R,S,hfactor⟩ := polynomial_central_factors p (E:ℂ) (a:ℂ) hp hder
  let r : ℝ → ℂ := fun y => R.eval (Complex.I*y)
  let s : ℝ → ℂ := fun y => S.eval (Complex.I*y)
  have h := central_real_limit a ha r s (by dsimp [r]; fun_prop) (by dsimp [s]; fun_prop)
  apply h.congr'
  filter_upwards with y
  have hf := hfactor (Complex.I*y)
  have he : p.eval ((E:ℂ)+Complex.I*y) = centralArgument a r y := by
    rw [hf.1]
    dsimp [centralArgument,centralLinear,r]
    push_cast
    ring
  rw [hf.2,he]
  rfl

theorem harper_central_real_limit (f : Flux) (E : ℝ) (hE : (P f).eval E = 0)
    (hcomp : ∀ z : ℂ, (¬ ∃ e ∈ fullSpectrum f, z = (e:ℂ)) →
      harperSiteGreen f z = ((P f).derivative.eval₂ (algebraMap ℝ ℂ) z/(f.q:ℂ))*
        squareSiteGreen ((P f).eval₂ (algebraMap ℝ ℂ) z)) :
    Tendsto (fun y : ℝ => (harperSiteGreen f ((E:ℂ)+Complex.I*y)).re)
      (𝓝[>] 0) (𝓝 0) := by
  let p : ℂ[X] := (P f).map (algebraMap ℝ ℂ)
  let a : ℝ := (P f).derivative.eval E
  have hm : E ∈ levelRoots f 0 := by rw [mem_levelRoots_iff]; simpa using hE
  have ha : a ≠ 0 := ((prop1_simple_roots f 0 (by constructor <;> norm_num)).2 E hm).2
  have hp : p.eval (E:ℂ) = 0 := by
    dsimp [p]
    rw [real_complex_map]
    simpa only [Complex.ofRealHom_eq_coe,hE,Complex.ofReal_zero] using
      (Polynomial.eval_map_apply (p := P f) Complex.ofRealHom E)
  have hder : p.derivative.eval (E:ℂ) = (a:ℂ) := by
    dsimp [p,a]
    rw [Polynomial.derivative_map,real_complex_map]
    simpa only [Complex.ofRealHom_eq_coe] using
      (Polynomial.eval_map_apply (p := (P f).derivative) Complex.ofRealHom E)
  have h := (central_polynomial_real_limit p E a hp hder ha).div_const (f.q:ℝ)
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hz : ¬ ∃ e ∈ fullSpectrum f, (E:ℂ)+Complex.I*y = (e:ℂ) := by
    rintro ⟨e,_,he⟩
    have hi := congrArg Complex.im he
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add] at hi
    exact (ne_of_gt hy) hi
  have hc := hcomp ((E:ℂ)+Complex.I*y) hz
  simp only [← Polynomial.eval_map,← Polynomial.derivative_map] at hc
  rw [hc]
  have he : ((P f).map (algebraMap ℝ ℂ)).derivative.eval ((E:ℂ)+Complex.I*y)/(f.q:ℂ)*
      squareSiteGreen (((P f).map (algebraMap ℝ ℂ)).eval ((E:ℂ)+Complex.I*y)) =
      (p.derivative.eval ((E:ℂ)+Complex.I*y)*squareSiteGreen (p.eval ((E:ℂ)+Complex.I*y)))/(f.q:ℂ) := by
    dsimp [p]
    ring
  have hqcast : (f.q:ℂ) = ((f.q:ℝ):ℂ) := by push_cast; rfl
  rw [he,hqcast,Complex.div_ofReal_re]

end HarperSquare.ProveSiteRes



