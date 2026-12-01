import HarperSquare.FoldProofs.Elementary
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Set
namespace HarperSquare.EdgeSteps

/-- The two independent uniform quarter angles in Proposition 9.4. -/
def quarterAngleMeasure : Measure ℝ :=
  ENNReal.ofReal (2/Real.pi) • volume.restrict (Ioc 0 (Real.pi/2))

/-- The independent fair sign, kept as a separate probability factor. -/
def fairSignMeasure : Measure ℝ :=
  ENNReal.ofReal (1/2 : ℝ) • Measure.dirac 1 +
    ENNReal.ofReal (1/2 : ℝ) • Measure.dirac (-1)

def twoAngleRadius (lam1 ψ₂ : ℝ) : ℝ :=
  Real.sqrt (lam1^2*Real.cos ψ₂^2+Real.sin ψ₂^2)

def signedAngleValue (p : ℝ × (ℝ × ℝ)) : ℝ :=
  p.1 * twoAngleRadius (Real.sin p.2.1) p.2.2

def signedAngleLaw : Measure ℝ :=
  Measure.map signedAngleValue
    (fairSignMeasure.prod (quarterAngleMeasure.prod quarterAngleMeasure))

instance quarterAngle_probability : IsProbabilityMeasure quarterAngleMeasure where
  measure_univ := by
    simp only [quarterAngleMeasure,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,smul_eq_mul]
    rw [Real.volume_Ioc]
    simp only [sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2/Real.pi)]
    have he : (2/Real.pi)*(Real.pi/2) = (1:ℝ) := by field_simp
    rw [he]
    exact ENNReal.ofReal_one

instance fairSign_probability : IsProbabilityMeasure fairSignMeasure where
  measure_univ := by
    simp only [fairSignMeasure,Measure.add_apply,Measure.smul_apply,measure_univ,
      smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num

lemma signedAngleValue_measurable : Measurable signedAngleValue := by
  unfold signedAngleValue twoAngleRadius
  fun_prop

/-- Mass one comes from the independent angles and fair sign themselves,
before identifying the density. -/
instance signedAngle_probability : IsProbabilityMeasure signedAngleLaw := by
  unfold signedAngleLaw
  infer_instance

lemma twoAngleRadius_sq (lam1 ψ₂ : ℝ) :
    twoAngleRadius lam1 ψ₂ ^ 2 = lam1^2*Real.cos ψ₂^2+Real.sin ψ₂^2 :=
  Real.sq_sqrt (by positivity)

lemma twoAngleRadius_bounds (lam1 ψ₂ : ℝ) (hlam : |lam1| ≤ 1) :
    0 ≤ twoAngleRadius lam1 ψ₂ ∧ twoAngleRadius lam1 ψ₂ ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hsq : lam1^2 ≤ 1 := (sq_le_one_iff_abs_le_one lam1).mpr hlam
  have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (Real.cos ψ₂))
  have hr := twoAngleRadius_sq lam1 ψ₂
  nlinarith [Real.sin_sq_add_cos_sq ψ₂, Real.sqrt_nonneg
    (lam1^2*Real.cos ψ₂^2+Real.sin ψ₂^2)]

/-- Proposition 9.4, first displayed kernel calculation: average over
the fair sign before integrating either angle. -/
lemma fair_sign_kernel (r x : ℝ) (hr : |r| ≤ 1) (hx : |x| < 1) :
    ((1-r*x)⁻¹+(1+r*x)⁻¹)/2 = (1-r^2*x^2)⁻¹ := by
  have hp : |r*x| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hr (abs_nonneg x)).trans_lt (by simpa using hx)
  have hm : 1-r*x ≠ 0 := by linarith [(abs_lt.mp hp).2]
  have hplus : 1+r*x ≠ 0 := by linarith [(abs_lt.mp hp).1]
  have hprod : 1-r^2*x^2 ≠ 0 := by
    have he : 1-r^2*x^2 = (1-r*x)*(1+r*x) := by ring
    rw [he]
    exact mul_ne_zero hm hplus
  field_simp
  <;> ring

/-- Proposition 9.4: the denominator for the tangent substitution in
the second angle. -/
lemma two_angle_kernel_denominator (lam1 ψ₂ x : ℝ) :
    1-(twoAngleRadius lam1 ψ₂)^2*x^2 =
      (1-lam1^2*x^2)*Real.cos ψ₂^2+(1-x^2)*Real.sin ψ₂^2 := by
  rw [twoAngleRadius_sq]
  nlinarith [Real.sin_sq_add_cos_sq ψ₂]

/-- Proposition 9.4, conditional density calculation, before dividing:
the two square-root factors in |lam| d|lam|. -/
lemma conditional_angle_jacobian (lam1 ψ₂ : ℝ) (hlam : 0 ≤ lam1) (hlam1 : lam1 ≤ 1)
    (hψ : ψ₂ ∈ Icc 0 (Real.pi/2)) :
    Real.sqrt (1-(twoAngleRadius lam1 ψ₂)^2) *
      Real.sqrt ((twoAngleRadius lam1 ψ₂)^2-lam1^2) =
        (1-lam1^2)*Real.sin ψ₂*Real.cos ψ₂ := by
  have hc : 0 ≤ Real.cos ψ₂ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos,hψ.1], hψ.2⟩
  have hs : 0 ≤ Real.sin ψ₂ := Real.sin_nonneg_of_mem_Icc
    ⟨hψ.1, by linarith [hψ.2,Real.pi_pos]⟩
  have hbase : 0 ≤ 1-lam1^2 := by nlinarith
  have he₁ : 1-(twoAngleRadius lam1 ψ₂)^2 = (1-lam1^2)*Real.cos ψ₂^2 := by
    rw [twoAngleRadius_sq]
    nlinarith [Real.sin_sq_add_cos_sq ψ₂]
  have he₂ : (twoAngleRadius lam1 ψ₂)^2-lam1^2 = (1-lam1^2)*Real.sin ψ₂^2 := by
    rw [twoAngleRadius_sq]
    nlinarith [congrArg (fun z : ℝ => lam1^2*z) (Real.sin_sq_add_cos_sq ψ₂)]
  rw [he₁,he₂, Real.sqrt_mul hbase,Real.sqrt_mul hbase,
    Real.sqrt_sq hc,Real.sqrt_sq hs]
  calc
    _ = (Real.sqrt (1-lam1^2))^2*Real.sin ψ₂*Real.cos ψ₂ := by ring
    _ = _ := by rw [Real.sq_sqrt hbase]

end HarperSquare.EdgeSteps
