import HarperSquare.MeasureTools
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.MainSteps

/-- §3, Step 2, in the existing kernel notation. -/
lemma edge_kernel_integral : IntegrableOn edgeKernel closedBand ∧
    (∫ x in closedBand, edgeKernel x) = Real.pi := inverse_sqrt_integral

/-- §3, Step 2: the displayed L¹ estimate, with its printed π constant. -/
theorem l1_error_le_pi (f : Flux) :
    (∫ x in closedBand, |error f x|) ≤ Real.pi*weightedError f := by
  have hi := (density_integrable_band f).sub reference_integrable_band
  calc
    _ ≤ ∫ x in closedBand, weightedError f*edgeKernel x :=
      integral_mono_ae hi.norm (edge_kernel_integral.1.const_mul _) (by
        filter_upwards [volume_closedBand_ae_band] with x hx
        exact error_weighted_bound f x hx)
    _ = _ := by rw [integral_const_mul,edge_kernel_integral.2]; ring

theorem l1_from_weighted (hw : UniformlyTendsToZero weightedError) :
    UniformlyTendsToZero (fun f => ∫ x in closedBand, |error f x|) := by
  intro ε hε
  obtain ⟨Q,hQ⟩ := hw (ε/Real.pi) (by positivity)
  refine ⟨Q,fun f hf => ?_⟩
  rw [abs_of_nonneg (integral_nonneg (fun x => abs_nonneg _))]
  have hh := hQ f hf
  rw [abs_of_nonneg (weightedError_nonneg f)] at hh
  have hsmall := (lt_div_iff₀ Real.pi_pos).mp hh
  exact (l1_error_le_pi f).trans_lt (by nlinarith [hsmall])

/-- The same L¹ limit in the existing extended-norm interface. -/
theorem l1_norm_from_weighted (hw : UniformlyTendsToZero weightedError) :
    UniformlyTendsToZeroE (fun f => lpError f 1 closedBand) := by
  intro ε hε
  obtain ⟨Q,hQ⟩ := l1_from_weighted hw ε hε
  refine ⟨Q,fun f hf => ?_⟩
  have hi := (density_integrable_band f).sub reference_integrable_band
  change Integrable (error f) (volume.restrict closedBand) at hi
  have he : lpError f 1 closedBand = ENNReal.ofReal (∫ x in closedBand, |error f x|) := by
    rw [lpError,ENNReal.ofReal_one,eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    simp only [Real.norm_eq_abs]
  change lpError f 1 closedBand < ENNReal.ofReal ε
  rw [he]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr ((le_abs_self _).trans_lt (hQ f hf))

end HarperSquare.MainSteps


