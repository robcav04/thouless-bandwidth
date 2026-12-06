import HarperSquare.EdgeSteps.SignedLawTests

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.EdgeSteps
open FoldProofs

lemma referenceDensity_even (r : ℝ) : referenceDensity (-r) = referenceDensity r := by
  have hM : M (-r) = M r := by simp only [M,K,delta,neg_sq]
  simp [referenceDensity,abs_neg,neg_sq,hM]

/-- Split the explicit signed density into its two halves and change
r to -r on the negative half. No reconstruction principle is used. -/
lemma referenceFold_positive_density_test (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ r, |Φ r| ≤ C) :
    (∫ r, Φ r ∂referenceFold) =
      ∫ r in (0:ℝ)..1,
        (Φ r+Φ (-r))*(r*M r/(Real.pi*Real.sqrt (1-r^2))) := by
  let f := fun r : ℝ => Φ r*referenceDensity r
  have hi : Integrable f := by
    apply (referenceDensity_integrable.const_mul C).mono'
      (hΦ.mul referenceDensity_measurable).aestronglyMeasurable
    filter_upwards with r
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (referenceDensity_nonnegative r)]
    exact mul_le_mul_of_nonneg_right (hbound r) (referenceDensity_nonnegative r)
  have hread : (∫ r, Φ r ∂referenceFold) = ∫ r, f r := by
    change (∫ r, Φ r ∂densityMeasure referenceDensity) = _
    rw [densityMeasure,integral_withDensity_eq_integral_toReal_smul
      referenceDensity_measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (referenceDensity_nonnegative _),smul_eq_mul,mul_comm,f]
  have hsplit : f = (fun r => (Ioo (-1:ℝ) 0).indicator f r+(Ioo (0:ℝ) 1).indicator f r) := by
    funext r
    by_cases hr : |r| < 1
    · rcases lt_trichotomy r 0 with hn | hz | hp
      · have hnmem : r ∈ Ioo (-1:ℝ) 0 := ⟨(abs_lt.mp hr).1,hn⟩
        have hnpos : r ∉ Ioo (0:ℝ) 1 := by intro hh; linarith [hh.1]
        simp [hnmem,hnpos]
      · simp [hz,f,referenceDensity]
      · have hpmem : r ∈ Ioo (0:ℝ) 1 := ⟨hp,(abs_lt.mp hr).2⟩
        have hpneg : r ∉ Ioo (-1:ℝ) 0 := by intro hh; linarith [hh.2]
        simp [hpmem,hpneg]
    · simp [indicator_apply,f,referenceDensity,hr]
  have hip : IntervalIntegrable f volume 0 1 := hi.intervalIntegrable
  have hin : IntervalIntegrable (fun r => f (-r)) volume 0 1 := by
    have hh := (IntervalIntegrable.iff_comp_neg (f := f) (a := (-1:ℝ)) (b := 0) (by finiteness)).mp
      hi.intervalIntegrable
    simpa using hh.symm
  calc
    _ = (∫ r in (-1:ℝ)..0, f r)+(∫ r in (0:ℝ)..1, f r) := by
      rw [hread]
      conv_lhs => rw [hsplit]
      rw [integral_add (hi.indicator measurableSet_Ioo) (hi.indicator measurableSet_Ioo),
        integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 0),
        ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    _ = (∫ r in (0:ℝ)..1, f (-r))+(∫ r in (0:ℝ)..1, f r) := by
      rw [intervalIntegral.integral_comp_neg]
      simp
    _ = ∫ r in (0:ℝ)..1, f (-r)+f r := (intervalIntegral.integral_add hin hip).symm
    _ = _ := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ r : ℝ ∂volume, r ≠ 1 := by apply ae_iff.mpr; simp
      filter_upwards [hne] with r hrne hr
      rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
      have hr1 : r < 1 := lt_of_le_of_ne hr.2 hrne
      dsimp [f]
      rw [referenceDensity_even,referenceDensity,if_pos (by simpa only [abs_of_pos hr.1] using hr1),
        abs_of_pos hr.1]
      ring

/-- Proposition 9.4: the density obtained from the conditional and
marginal substitutions is exactly the pushforward of the independent
signed two-angle probability. Equality is checked on bounded indicators,
so it identifies the whole law and its absence of atoms. -/
theorem signedAngleLaw_eq_referenceFold : signedAngleLaw = referenceFold := by
  haveI : IsFiniteMeasure referenceFold :=
    isFiniteMeasure_withDensity_ofReal referenceDensity_integrable.hasFiniteIntegral
  ext s hs
  let Φ := s.indicator (fun _ : ℝ => (1:ℝ))
  have hm : Measurable Φ := measurable_const.indicator hs
  have hb (r : ℝ) : |Φ r| ≤ 1 := by
    dsimp [Φ]
    by_cases hr : r ∈ s <;> simp [hr]
  have hi := (signedAngle_positive_density_test Φ hm 1 (by norm_num) hb).trans
    (referenceFold_positive_density_test Φ hm 1 (by norm_num) hb).symm
  have hr : (signedAngleLaw s).toReal = (referenceFold s).toReal := by
    simpa only [Φ,integral_indicator_const (1:ℝ) hs,smul_eq_mul,mul_one,measureReal_def] using hi
  calc
    signedAngleLaw s = ENNReal.ofReal (signedAngleLaw s).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = ENNReal.ofReal (referenceFold s).toReal := by rw [hr]
    _ = referenceFold s := ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem reference_probability : referenceFold univ = 1 := by
  rw [← signedAngleLaw_eq_referenceFold]
  exact measure_univ

end HarperSquare.EdgeSteps
