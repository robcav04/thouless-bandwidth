import HarperSquare.EdgeSteps.EnergyPrerequisites
import HarperSquare.ProveEdges.CauchyCoarea

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveEdges

/-- The real coarea step used in Proposition 9.2, Step 3. -/
lemma real_coarea_test (f : Flux) (Φ : ℝ → ℝ) (hΦ : Measurable Φ) :
    (∫ s, Φ s*g f s) = (f.q:ℝ)/4*∫ E, Φ ((P f).eval E/4) := by
  have hm := (density_measurable f (prop1_polynomial f).2.1).ennreal_ofReal
  have hh : (∫ s, Φ s*g f s) = ∫ s, Φ s ∂densityMeasure (g f) := by
    rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (density_nonnegative f _), smul_eq_mul, mul_comm]
  rw [hh, ← prop1_coarea f, energyMeasure, integral_smul_measure,
    integral_map ((P f).continuous.div_const 4).measurable.aemeasurable hΦ.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma real_coarea_integrable_reverse (f : Flux) (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (hi : Integrable (fun s => Φ s*g f s)) :
    Integrable (fun E => Φ ((P f).eval E/4)) := by
  have hm := (density_measurable f (prop1_polynomial f).2.1).ennreal_ofReal
  have hd : Integrable Φ (densityMeasure (g f)) :=
    (integrable_withDensity_iff_integrable_smul' hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr (by
        simpa only [ENNReal.toReal_ofReal (density_nonnegative f _), smul_eq_mul, mul_comm] using hi)
  rw [← prop1_coarea f, energyMeasure] at hd
  have hqp : 0 < (f.q:ℝ)/4 := div_pos (Nat.cast_pos.mpr f.q_pos) (by norm_num)
  have hmap := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hqp).ne'
    ENNReal.ofReal_ne_top).mp hd
  exact (integrable_map_measure hΦ.aestronglyMeasurable
    ((P f).continuous.div_const 4).measurable.aemeasurable).mp hmap

def weightedGapKernel (x s : ℝ) : ℝ := by
  classical
  exact if s ∈ exterior then FoldProofs.heightKernel (1/s) x*FoldProofs.exteriorWeight s else 0

lemma weightedGapKernel_measurable (x : ℝ) : Measurable (weightedGapKernel x) := by
  unfold weightedGapKernel FoldProofs.heightKernel FoldProofs.exteriorWeight
  apply Measurable.ite (show MeasurableSet exterior from
    (isOpen_lt continuous_const continuous_abs).measurableSet)
    (by fun_prop) measurable_const

lemma weightedGapKernel_integrable (f : Flux) (x : ℝ) (hx : x ∈ band) :
    Integrable (fun s => weightedGapKernel x s*g f s) := by
  have he : (fun s => weightedGapKernel x s*g f s) =
      exterior.indicator (fun s => FoldProofs.heightKernel (1/s) x*FoldProofs.exteriorWeight s*g f s) := by
    funext s
    by_cases hs : s ∈ exterior <;> simp [weightedGapKernel, hs]
  rw [he, integrable_indicator_iff (by exact (isOpen_lt continuous_const continuous_abs).measurableSet)]
  have hmeas : Measurable (fun s => FoldProofs.heightKernel (1/s) x*FoldProofs.exteriorWeight s*g f s) := by
    have hk : Measurable (fun s : ℝ => FoldProofs.heightKernel (1/s) x*FoldProofs.exteriorWeight s) := by
      unfold FoldProofs.heightKernel FoldProofs.exteriorWeight
      fun_prop
    exact hk.mul (density_measurable f (prop1_polynomial f).2.1)
  apply ((prop2_exterior_finiteness f).const_mul (2:ℝ)).mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (show MeasurableSet exterior from
    (isOpen_lt continuous_const continuous_abs).measurableSet)] with s hs
  have hsp : 1 < |s| := hs
  have hrecip : 1/s ∈ band := by
    apply abs_lt.mp
    rw [abs_div, abs_one]
    exact (div_lt_one (by linarith : 0 < |s|)).mpr hsp
  have hb := FoldProofs.heightKernel_bound (1/s) x hrecip ⟨hx.1.le,hx.2.le⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (FoldProofs.exteriorWeight_nonneg s), abs_of_nonneg (density_nonnegative f s)]
  nlinarith [mul_le_mul_of_nonneg_right hb
    (mul_nonneg (FoldProofs.exteriorWeight_nonneg s) (density_nonnegative f s))]

/-- Reciprocal substitution on the gaps, Proposition 9.2, Step 3.
This uses only the Jacobian formula, not harmonic reconstruction. -/
lemma weighted_gap_reciprocal_integral (f : Flux) (x : ℝ) :
    (∫ s, weightedGapKernel x s*g f s) =
      Real.pi*FoldProofs.continuousFoldHeight (densityMeasure (foldDensity f)) x := by
  have he := FoldProofs.reciprocal_density_test (g f)
    (density_measurable f (prop1_polynomial f).2.1) (density_nonnegative f)
    (fun t => FoldProofs.heightKernel t x)
  have hfun : (fun s => weightedGapKernel x s*g f s) =
      exterior.indicator (fun s => FoldProofs.heightKernel (1/s) x*FoldProofs.exteriorWeight s*g f s) := by
    funext s
    by_cases hs : s ∈ exterior <;> simp [weightedGapKernel, hs]
  rw [hfun, integral_indicator (show MeasurableSet exterior from
    (isOpen_lt continuous_const continuous_abs).measurableSet)]
  change _ = Real.pi*(∫ t, FoldProofs.heightKernel t x ∂densityMeasure (FoldProofs.reciprocalDensity (g f)))
  rw [he]
  field_simp

end HarperSquare.ProveEdges
