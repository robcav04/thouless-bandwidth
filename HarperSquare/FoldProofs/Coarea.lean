import HarperSquare.EnergyCoarea

noncomputable section
open scoped ENNReal NNReal Topology
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.FoldProofs

theorem measurable_coarea_integrable (f : Flux) (hdeg : (P f).natDegree = f.q)
    (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (hi : Integrable (fun E => Φ ((P f).eval E/4))) :
    Integrable (fun x => Φ x*g f x) := by
  have hn (x : ℝ) : 0 ≤ g f x :=
    Finset.sum_nonneg fun e _ => div_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hm := (density_measurable f hdeg).ennreal_ofReal
  have hmap : Integrable Φ (Measure.map (fun E => (P f).eval E/4) volume) :=
    (integrable_map_measure hΦ.aestronglyMeasurable
      ((P f).continuous.div_const 4).measurable.aemeasurable).mpr hi
  have henergy : Integrable Φ (energyMeasure f) := hmap.smul_measure ENNReal.ofReal_ne_top
  rw [energy_coarea_of_degree f hdeg] at henergy
  have hh := (integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).mp henergy
  simpa only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_comm] using hh

end HarperSquare.FoldProofs
