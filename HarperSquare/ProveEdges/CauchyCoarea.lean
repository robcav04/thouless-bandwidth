import HarperSquare.ProveEdges.PolynomialContour
import HarperSquare.FoldProofs.Coarea

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Polynomial Filter Set
namespace HarperSquare.ProveEdges

/-- The change of variables in (2.4), retaining complex test functions. -/
lemma complex_coarea_test (f : Flux) (Φ : ℝ → ℂ) (hΦ : Measurable Φ) :
    (∫ x, (g f x:ℂ)*Φ x) = ((f.q:ℝ)/4:ℂ)*∫ E, Φ ((P f).eval E/4) := by
  have hm := (density_measurable f (prop1_polynomial f).2.1).ennreal_ofReal
  have hi := integral_withDensity_eq_integral_toReal_smul (μ := volume) hm
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) Φ
  have hformula : (∫ x, (g f x:ℂ)*Φ x) = ∫ x, Φ x ∂densityMeasure (g f) := by
    simpa only [densityMeasure, ENNReal.toReal_ofReal (density_nonnegative f _),
      Complex.real_smul] using hi.symm
  rw [hformula, ← prop1_coarea f, energyMeasure, integral_smul_measure,
    integral_map ((P f).continuous.div_const 4).measurable.aemeasurable hΦ.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  push_cast
  rfl

lemma complex_coarea_integrable (f : Flux) (Φ : ℝ → ℂ) (hΦ : Measurable Φ)
    (hi : Integrable (fun E => Φ ((P f).eval E/4))) :
    Integrable (fun x => (g f x:ℂ)*Φ x) := by
  have hm := (density_measurable f (prop1_polynomial f).2.1).ennreal_ofReal
  have hmap : Integrable Φ (Measure.map (fun E => (P f).eval E/4) volume) :=
    (integrable_map_measure hΦ.aestronglyMeasurable
      ((P f).continuous.div_const 4).measurable.aemeasurable).mpr hi
  have henergy : Integrable Φ (energyMeasure f) := hmap.smul_measure ENNReal.ofReal_ne_top
  rw [prop1_coarea f] at henergy
  have hh := (integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).mp henergy
  simpa only [ENNReal.toReal_ofReal (density_nonnegative f _), Complex.real_smul] using hh

lemma density_cauchy_integrable (f : Flux) (hq : 1 < f.q) (z : ℂ) (hz : 0 < z.im) :
    Integrable (fun x : ℝ => (g f x:ℂ)/(x-z)) := by
  have hp : Integrable (fun E : ℝ => ((((P f).eval E/4:ℝ):ℂ)-z)⁻¹) := by
    convert (energy_inverse_integrable f hq z hz).const_mul (4:ℂ) using 1
    funext E
    push_cast
    field_simp
    <;> ring
  simpa only [div_eq_mul_inv] using complex_coarea_integrable f
    (fun x : ℝ => ((x:ℂ)-z)⁻¹) (by fun_prop) hp

lemma density_cauchy_energy_identity (f : Flux) (z : ℂ) :
    (∫ x : ℝ, (g f x:ℂ)/(x-z)) =
      (f.q:ℂ)*∫ E : ℝ, ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹ := by
  have hh := complex_coarea_test f (fun x : ℝ => ((x:ℂ)-z)⁻¹) (by fun_prop)
  have he : (fun E : ℝ => ((((P f).eval E/4:ℝ):ℂ)-z)⁻¹) =
      (fun E : ℝ => (4:ℂ)*((((P f).eval E:ℝ):ℂ)-4*z)⁻¹) := by
    funext E
    push_cast
    field_simp
    <;> ring
  rw [he, MeasureTheory.integral_const_mul] at hh
  simp only [← div_eq_mul_inv] at hh
  convert hh using 1
  push_cast
  ring

end HarperSquare.ProveEdges
