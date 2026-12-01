import HarperSquare.EdgeSteps.SymmetricLift
import HarperSquare.EdgeSteps.BoundaryCoordinates
import HarperSquare.EdgeSteps.ReferenceRepresentation

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.EdgeSteps

/-- The usual disk Poisson kernel on the real diameter. -/
def boundaryPoissonValue (d : ℝ) (w : ℂ) : ℝ :=
  (1-d^2)/(1-2*d*w.re+d^2)

/-- The boundary introduction before Proposition 9.2: the symmetric
lift turns the exterior transform of any probability on the closed band
into its disk Poisson integral. Integrability follows from the bounded
band kernel, and the merging endpoints require no exception. -/
theorem symmetric_lift_poisson (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ closedBandᶜ = 0) (d : ℝ) (hd : |d| < 1) :
    (∫ w, boundaryPoissonValue d w ∂symmetricBoundaryLift μ) =
      foldTransform μ (ProveResults.diskLevel d) := by
  let x := ProveResults.diskLevel d
  have hx : |x| < 1 := abs_lt.mpr (ProveResults.diskLevel_mem d hd)
  let H := fun lam : ℝ => Real.sqrt (1-x^2)*boundedFoldKernel x lam
  have hH : Integrable H μ := by
    apply ((integrable_const ((1-|x|)⁻¹)).mono'
      (boundedFoldKernel_measurable x).aestronglyMeasurable
      (Eventually.of_forall fun r => by simpa only [Real.norm_eq_abs] using boundedFoldKernel_bound x hx r)).const_mul (Real.sqrt (1-x^2))
  have ha : ∀ᵐ lam ∂μ, lam ∈ closedBand := mem_ae_iff.mpr hμ
  have hm : Measurable (boundaryPoissonValue d) := by unfold boundaryPoissonValue; fun_prop
  have heU : (fun lam => boundaryPoissonValue d (upperBoundaryPoint lam)) =ᵐ[μ] H := by
    filter_upwards [ha] with lam hlam
    unfold boundaryPoissonValue H boundedFoldKernel
    rw [(boundary_points_project lam hlam).1,boundary_poisson_kernel d lam hd,clampUnit_eq lam hlam]
    rfl
  have heL : (fun lam => boundaryPoissonValue d (lowerBoundaryPoint lam)) =ᵐ[μ] H := by
    filter_upwards [ha] with lam hlam
    unfold boundaryPoissonValue H boundedFoldKernel
    rw [(boundary_points_project lam hlam).2,boundary_poisson_kernel d lam hd,clampUnit_eq lam hlam]
    rfl
  have hiU : Integrable (boundaryPoissonValue d) (μ.map upperBoundaryPoint) :=
    (integrable_map_measure hm.aestronglyMeasurable upperBoundaryPoint_measurable.aemeasurable).mpr (by simpa only [Function.comp_def] using hH.congr heU.symm)
  have hiL : Integrable (boundaryPoissonValue d) (μ.map lowerBoundaryPoint) :=
    (integrable_map_measure hm.aestronglyMeasurable lowerBoundaryPoint_measurable.aemeasurable).mpr (by simpa only [Function.comp_def] using hH.congr heL.symm)
  rw [symmetricBoundaryLift,integral_add_measure
    (hiU.smul_measure ENNReal.ofReal_ne_top) (hiL.smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),smul_eq_mul]
  rw [integral_map upperBoundaryPoint_measurable.aemeasurable hm.aestronglyMeasurable,
    integral_map lowerBoundaryPoint_measurable.aemeasurable hm.aestronglyMeasurable,
    integral_congr_ae heU,integral_congr_ae heL]
  have he : (∫ lam, H lam ∂μ) = foldTransform μ x := by
    unfold H foldTransform
    rw [integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards [ha] with lam hlam
    unfold boundedFoldKernel
    rw [clampUnit_eq lam hlam]
  rw [he]
  ring

end HarperSquare.EdgeSteps

