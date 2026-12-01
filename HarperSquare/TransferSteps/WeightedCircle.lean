import HarperSquare.MeasureTools
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Proposition 4.2: the explicit k'-pushforward of R dk'/(2π).
The following change-of-measure lemma is only the formal definition of
integration against that pushforward. -/
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Set
namespace HarperSquare.TransferSteps

def weightedCircle (r : ℝ → ℝ) (w : ℝ → ℂ) : Measure ℂ :=
  ENNReal.ofReal ((2*Real.pi)⁻¹) • Measure.map w
    ((volume.restrict (Ioc 0 (2*Real.pi))).withDensity (fun a => ENNReal.ofReal (r a)))

theorem weightedCircle_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (r : ℝ → ℝ) (w : ℝ → ℂ) (hr : Measurable r) (hw : Measurable w)
    (hr0 : ∀ a, 0≤r a) (H : ℂ → E) (hH : Measurable H) :
    (∫ z, H z ∂weightedCircle r w) =
      (2*Real.pi)⁻¹ • ∫ a in (0:ℝ)..2*Real.pi, r a • H (w a) := by
  rw [weightedCircle,integral_smul_measure,
    integral_map hw.aemeasurable hH.aestronglyMeasurable]
  have hh := integral_withDensity_eq_integral_toReal_smul
    (μ := volume.restrict (Ioc (0:ℝ) (2*Real.pi)))
    (f := fun a : ℝ => ENNReal.ofReal (r a))
    (by fun_prop) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
    (fun a => H (w a))
  rw [hh]
  simp only [ENNReal.toReal_ofReal (by positivity : 0≤(2*Real.pi)⁻¹)]
  simp_rw [ENNReal.toReal_ofReal (hr0 _)]
  rw [intervalIntegral.integral_of_le (by positivity)]

theorem weightedCircle_finite (r : ℝ → ℝ) (w : ℝ → ℂ)
    (hr : IntervalIntegrable r volume 0 (2*Real.pi)) :
    IsFiniteMeasure (weightedCircle r w) := by
  haveI : IsFiniteMeasure
      ((volume.restrict (Ioc 0 (2*Real.pi))).withDensity (fun a => ENNReal.ofReal (r a))) :=
    isFiniteMeasure_withDensity_ofReal hr.1.2
  haveI : IsFiniteMeasure (Measure.map w ((volume.restrict (Ioc 0 (2*Real.pi))).withDensity
      (fun a => ENNReal.ofReal (r a)))) := Measure.isFiniteMeasure_map _ _
  constructor
  rw [weightedCircle,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end HarperSquare.TransferSteps
