import HarperSquare.Supplement
import HarperSquare.MainSteps.EdgeIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

noncomputable section
open scoped ENNReal NNReal Topology
open MeasureTheory Filter Set
namespace HarperSquare

lemma reference_stronglyMeasurable : StronglyMeasurable M := by
  have hf : StronglyMeasurable (fun z : ℝ × ℝ => (delta z.1 z.2)⁻¹) := by
    dsimp [delta]
    fun_prop
  have hi := hf.integral_prod_right' (ν := volume.restrict (Ioc 0 (Real.pi/2)))
  have hm : M = (fun x => (2/Real.pi)*∫ ψ in Ioc 0 (Real.pi/2), (delta x ψ)⁻¹) := by
    funext x
    rw [M, K, intervalIntegral.integral_of_le (by positivity)]
  rw [hm]
  exact stronglyMeasurable_const.mul hi

lemma density_ae_measurable (f : Flux) :
    AEStronglyMeasurable (g f) (volume.restrict closedBand) := by
  have hc : ContinuousOn (g f) band := fun x hx =>
    (density_analytic f x hx).continuousAt.continuousWithinAt
  have he : volume.restrict band = volume.restrict closedBand :=
    Measure.restrict_congr_set (show band =ᵐ[volume] closedBand from Ioo_ae_eq_Icc)
  rw [← he]
  exact hc.aestronglyMeasurable (show MeasurableSet band from measurableSet_Ioo)

def edgeKernel (x : ℝ) : ℝ := (Real.sqrt (1-x^2))⁻¹

lemma edgeKernel_pos (x : ℝ) (hx : x ∈ band) : 0 < edgeKernel x := by
  have h := mul_pos (show 0 < 1-x by linarith [hx.2])
    (show 0 < 1+x by linarith [hx.1])
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  nlinarith

lemma density_envelope (f : Flux) (x : ℝ) (hx : x ∈ band) :
    |g f x| ≤ 2*edgeKernel x := by
  -- §3, Step 2: divide the b=0 edge bound by the positive square root.
  have hw := MainSteps.weighted_density_bound f x hx
  have hp : 0 < Real.sqrt (1-x^2) := inv_pos.mp (edgeKernel_pos x hx)
  rw [abs_mul, abs_of_pos hp] at hw
  change |g f x| ≤ 2/Real.sqrt (1-x^2)
  exact (le_div_iff₀ hp).mpr (by nlinarith)

lemma reference_envelope (x : ℝ) (hx : x ∈ band) :
    |M x| ≤ 2*edgeKernel x := by
  -- §3, Step 2: the angular integrand is bounded by 1.
  have hw := MainSteps.weighted_reference_bound x (abs_lt.mpr hx)
  have hp : 0 < Real.sqrt (1-x^2) := inv_pos.mp (edgeKernel_pos x hx)
  rw [abs_mul,abs_of_pos hp] at hw
  change |M x| ≤ 2/Real.sqrt (1-x^2)
  apply (le_div_iff₀ hp).mpr
  nlinarith

lemma volume_closedBand_ae_band : ∀ᵐ x ∂volume.restrict closedBand, x ∈ band := by
  rw [← Measure.restrict_congr_set (show band =ᵐ[volume] closedBand from Ioo_ae_eq_Icc)]
  exact ae_restrict_mem (show MeasurableSet band from measurableSet_Ioo)

lemma density_integrable_band (f : Flux) : Integrable (g f) (volume.restrict closedBand) := by
  -- §3, Step 2: the elementary inverse-square-root kernel has integral π.
  have hi : Integrable edgeKernel (volume.restrict closedBand) :=
    MainSteps.inverse_sqrt_integral.1
  apply (hi.const_mul 2).mono' (density_ae_measurable f)
  filter_upwards [volume_closedBand_ae_band] with x hx
  simpa only [Real.norm_eq_abs] using density_envelope f x hx

lemma reference_integrable_band : Integrable M (volume.restrict closedBand) := by
  -- §3, Step 2: the elementary inverse-square-root kernel has integral π.
  have hi : Integrable edgeKernel (volume.restrict closedBand) :=
    MainSteps.inverse_sqrt_integral.1
  apply (hi.const_mul 2).mono' reference_stronglyMeasurable.aestronglyMeasurable
  filter_upwards [volume_closedBand_ae_band] with x hx
  simpa only [Real.norm_eq_abs] using reference_envelope x hx

lemma density_intervalIntegrable (f : Flux) : IntervalIntegrable (g f) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr (density_integrable_band f)

lemma reference_intervalIntegrable : IntervalIntegrable M volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr reference_integrable_band

/-- The filter keeps the numerator uniform while the denominator grows. -/
def denominatorFilter : Filter Flux := Filter.comap Flux.q atTop

instance : denominatorFilter.IsCountablyGenerated := by
  change (Filter.comap Flux.q atTop).IsCountablyGenerated
  infer_instance

lemma uniform_zero_iff (a : Flux → ℝ) : UniformlyTendsToZero a ↔
    Tendsto a denominatorFilter (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    obtain ⟨Q, hQ⟩ := h ε hε
    apply Filter.eventually_comap.mpr
    filter_upwards [eventually_ge_atTop Q] with q hq
    intro f hf
    simpa only [dist_zero_right, Real.norm_eq_abs] using hQ f (hf ▸ hq)
  · intro h ε hε
    have he := Filter.eventually_comap.mp (h ε hε)
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp he
    refine ⟨Q, fun f hf => ?_⟩
    simpa only [dist_zero_right, Real.norm_eq_abs] using hQ f.q hf f rfl

lemma weightedError_nonneg (f : Flux) : 0 ≤ weightedError f := by
  have hx : (0:ℝ) ∈ band := by constructor <;> norm_num
  exact (abs_nonneg _).trans (le_csSup (weighted_error_bounded f) ⟨0, hx, rfl⟩)

lemma error_weighted_bound (f : Flux) (x : ℝ) (hx : x ∈ band) :
    |error f x| ≤ weightedError f*edgeKernel x := by
  have hh : |Real.sqrt (1-x^2)*error f x| ≤ weightedError f :=
    le_csSup (weighted_error_bounded f) ⟨x, hx, rfl⟩
  have hp : 0 < Real.sqrt (1-x^2) := inv_pos.mp (edgeKernel_pos x hx)
  rw [abs_mul, abs_of_pos hp] at hh
  change |error f x| ≤ weightedError f/Real.sqrt (1-x^2)
  apply (le_div_iff₀ hp).mpr
  linarith

end HarperSquare
