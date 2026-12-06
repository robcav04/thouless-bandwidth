import HarperSquare.ProveResults.SamplingBias
import HarperSquare.PreprintCentral

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

lemma periodic_out {E : Type*} (F : ℝ → E)
    (hp : Function.Periodic F (2*Real.pi)) (k : Circle) :
    hp.lift k = F (Quotient.out k) := by
  have hh := congrArg hp.lift (Quotient.out_eq k)
  exact hh.symm

lemma scan_periodic (f : Flux) (x : ℝ) (hx : x ∈ band) :
    Function.Periodic (fun k => (R f k (4*x) : ℂ)) (2*Real.pi) := by
  intro k
  apply congrArg Complex.ofReal
  apply prop7.periodic
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
  nlinarith [abs_lt.mpr hx]

def scanCircle (f : Flux) (x : ℝ) (hx : x ∈ band) : C(Circle, ℂ) where
  toFun := (scan_periodic f x hx).lift
  continuous_toFun := by
    apply continuous_coinduced_dom.mpr
    apply continuous_iff_continuousAt.mpr
    intro k
    have ht : |4*x| < 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
      nlinarith [abs_lt.mpr hx]
    have hc := (prop7.analytic f k (4*x) ht).continuousAt.comp
      (f := fun a : ℝ => (a, 4*x))
      (continuous_id.prodMk continuous_const).continuousAt
    exact Complex.continuous_ofReal.continuousAt.comp hc

lemma scanCircle_out (f : Flux) (x : ℝ) (hx : x ∈ band) (k : Circle) :
    scanCircle f x hx k = (R f (Quotient.out k) (4*x) : ℂ) :=
  periodic_out _ (scan_periodic f x hx) k

lemma scanCircle_coe (f : Flux) (x : ℝ) (hx : x ∈ band) (k : ℝ) :
    scanCircle f x hx (k : Circle) = (R f k (4*x) : ℂ) := rfl

lemma scanCircle_coefficient (f : Flux) (x : ℝ) (hx : x ∈ band) (n : ℤ) :
    fourierCoeff (scanCircle f x hx) n = B f n (4*x) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add, smul_eq_mul, scanCircle_coe, fourier_phase, Int.cast_neg,
    one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat, B]

/-- Integrate the cosine expansion against the example's density. Only
the constant and first harmonic survive (Appendix B, example after B.4). -/
lemma scan_bias_identity (ε : ℝ) (hε : 0 < ε ∧ ε < 1)
    (f : Flux) (x : ℝ) (hx : x ∈ band) :
    (∫ k : Circle, R f (Quotient.out k) (4*x) ∂biasMeasure ε) - M x =
      ε * (B f 1 (4*x)).re := by
  let F := scanCircle f x hx
  have hi (n : ℤ) : Integrable (fun k : Circle => fourier n k * F k)
      AddCircle.haarAddCircle := circle_integrable _ ((fourier n) * F)
  have he : (fun k : Circle => (biasWeight ε k : ℂ) * F k) =
      (fun k => F k + (ε : ℂ)/2 *
        (fourier 1 k * F k + fourier (-1) k * F k)) := by
    funext k
    rw [biasWeight_character]
    ring
  have hh := integral_bias ε hε F
  have hs : Integrable (fun k : Circle => (ε : ℂ)/2 *
      (fourier 1 k * F k + fourier (-1) k * F k)) AddCircle.haarAddCircle :=
    ((hi 1).add (hi (-1))).const_mul _
  rw [he, integral_add (circle_integrable _ F) hs, integral_const_mul,
    integral_add (hi 1) (hi (-1))] at hh
  have hF0 : (∫ k, F k ∂AddCircle.haarAddCircle) = B f 0 (4*x) := by
    have hc := scanCircle_coefficient f x hx 0
    simpa [fourierCoeff] using hc
  have hF1 : (∫ k, fourier 1 k * F k ∂AddCircle.haarAddCircle) = B f (-1) (4*x) := by
    simpa only [fourierCoeff, neg_neg, smul_eq_mul] using
      scanCircle_coefficient f x hx (-1)
  have hFm1 : (∫ k, fourier (-1) k * F k ∂AddCircle.haarAddCircle) = B f 1 (4*x) := by
    exact scanCircle_coefficient f x hx 1
  have ht : |4*x| < 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith [abs_lt.mpr hx]
  rw [hF0, hF1, hFm1, layers_negative prop7 f 1 (4*x) ht,
    mean_interface.mean f x hx] at hh
  have hreal := congrArg Complex.re hh
  have hleft : (∫ k, F k ∂biasMeasure ε).re =
      ∫ k : Circle, R f (Quotient.out k) (4*x) ∂biasMeasure ε := by
    simp_rw [F, scanCircle_out, integral_complex_ofReal, Complex.ofReal_re]
  rw [hleft] at hreal
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.div_re, Complex.ofReal_im] at hreal
  norm_num at hreal
  linarith

lemma scaled_layer_differentiable (f : Flux) (n : ℤ) :
    DifferentiableAt ℝ (fun x : ℝ => B f n (4*x)) 0 := by
  obtain ⟨ε, hε, F, hF, hreal, _⟩ := Preprint.local_complex_fourier f
  have ha : AnalyticAt ℂ (F n) 0 := (hF n) 0 (by simpa using hε)
  have har : AnalyticAt ℝ (fun x : ℝ => F n (x : ℂ)) 0 :=
    (ha.restrictScalars (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt (0 : ℝ)) rfl
  have he : (fun x : ℝ => F n (x : ℂ)) =ᶠ[𝓝 0]
      (fun x => B f n (4*x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ε) ε by
      constructor <;> linarith)] with x hx
    exact hreal n x (abs_lt.mpr hx)
  exact har.differentiableAt.congr_of_eventuallyEq he.symm

lemma first_layer_derivative (f : Flux) :
    HasDerivAt (fun x : ℝ => (B f 1 (4*x)).re) (chi f/(2*f.q)) 0 := by
  have hb := (scaled_layer_differentiable f 1).hasDerivAt
  have hc := (Preprint.taylor_cost f 1 1).2.2
  simp only [Preprint.scaledLayerTaylor, taylor, Nat.factorial_one, Nat.cast_one,
    inv_one, iteratedDeriv_one, one_smul, pow_one, LegendreValue,
    Finset.sum_range_succ, Finset.sum_range_zero] at hc
  have hq : (f.q : ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hd : (deriv (fun x : ℝ => B f 1 (4*x)) 0).re = chi f/(2*f.q) := by
    have hh := congrArg Complex.re hc
    simp at hh
    apply (eq_div_iff (mul_ne_zero (by norm_num) hq)).mpr
    nlinarith
  rw [← hd]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hb

end HarperSquare.ProveResults
