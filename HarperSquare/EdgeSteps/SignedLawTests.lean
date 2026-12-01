import HarperSquare.EdgeSteps.TriangleKernel
import HarperSquare.FoldProofs.ReferenceFinite

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.EdgeSteps

lemma quarterAngle_integral (Φ : ℝ → ℝ) :
    (∫ ψ, Φ ψ ∂quarterAngleMeasure) =
      (2/Real.pi)*(∫ ψ in (0:ℝ)..Real.pi/2, Φ ψ) := by
  rw [quarterAngleMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2/Real.pi),smul_eq_mul,
    intervalIntegral.integral_of_le Real.pi_div_two_pos.le]

lemma quarterPair_integral (H : ℝ × ℝ → ℝ) (hm : Measurable H)
    (C : ℝ) (hbound : ∀ p, |H p| ≤ C) :
    (∫ p, H p ∂quarterAngleMeasure.prod quarterAngleMeasure) =
      (2/Real.pi)^2*(∫ ψ₁ in (0:ℝ)..Real.pi/2,
        ∫ ψ₂ in (0:ℝ)..Real.pi/2, H (ψ₁,ψ₂)) := by
  have hi : Integrable H (quarterAngleMeasure.prod quarterAngleMeasure) := by
    apply (integrable_const C).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using hbound p)
  rw [integral_prod H hi]
  simp_rw [quarterAngle_integral]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Expectation under the independent sign and two quarter angles,
for every bounded measurable test. -/
lemma signedAngle_integral (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (C : ℝ) (hbound : ∀ r, |Φ r| ≤ C) :
    (∫ r, Φ r ∂signedAngleLaw) = (2/Real.pi)^2*
      (∫ ψ₁ in (0:ℝ)..Real.pi/2, ∫ ψ₂ in (0:ℝ)..Real.pi/2,
        (Φ (twoAngleRadius (Real.sin ψ₁) ψ₂)+
          Φ (-twoAngleRadius (Real.sin ψ₁) ψ₂))/2) := by
  let H := fun s : ℝ => ∫ p : ℝ × ℝ,
    Φ (s*twoAngleRadius (Real.sin p.1) p.2) ∂quarterAngleMeasure.prod quarterAngleMeasure
  have hi : Integrable (fun p : ℝ × (ℝ × ℝ) => Φ (signedAngleValue p))
      (fairSignMeasure.prod (quarterAngleMeasure.prod quarterAngleMeasure)) := by
    apply (integrable_const C).mono' (hΦ.comp signedAngleValue_measurable).aestronglyMeasurable
    exact Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs,Function.comp_def] using hbound (signedAngleValue p))
  have hplus : Integrable H (ENNReal.ofReal (1/2:ℝ) • Measure.dirac 1) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have hminus : Integrable H (ENNReal.ofReal (1/2:ℝ) • Measure.dirac (-1)) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have him (s : ℝ) : Measurable (fun p : ℝ × ℝ => Φ (s*twoAngleRadius (Real.sin p.1) p.2)) := by
    apply hΦ.comp
    unfold twoAngleRadius
    fun_prop
  have hip (s : ℝ) : Integrable (fun p : ℝ × ℝ => Φ (s*twoAngleRadius (Real.sin p.1) p.2))
      (quarterAngleMeasure.prod quarterAngleMeasure) := by
    apply (integrable_const C).mono' (him s).aestronglyMeasurable
    exact Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using hbound _)
  rw [signedAngleLaw,integral_map signedAngleValue_measurable.aemeasurable hΦ.aestronglyMeasurable,
    integral_prod _ hi]
  change (∫ s, H s ∂fairSignMeasure) = _
  rw [fairSignMeasure,integral_add_measure hplus hminus]
  simp only [integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),smul_eq_mul]
  let A := fun p : ℝ × ℝ => (Φ (twoAngleRadius (Real.sin p.1) p.2)+
    Φ (-twoAngleRadius (Real.sin p.1) p.2))/2
  have hA : Measurable A := by
    change Measurable (fun p : ℝ × ℝ => (Φ (twoAngleRadius (Real.sin p.1) p.2)+
      Φ (-twoAngleRadius (Real.sin p.1) p.2))/2)
    simpa only [one_mul,neg_one_mul,Pi.add_apply] using ((him 1).add (him (-1))).div_const 2
  have hAbound (p : ℝ × ℝ) : |A p| ≤ C := by
    have hp := abs_add_le (Φ (twoAngleRadius (Real.sin p.1) p.2))
      (Φ (-twoAngleRadius (Real.sin p.1) p.2))
    dsimp [A]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [hbound (twoAngleRadius (Real.sin p.1) p.2),hbound (-twoAngleRadius (Real.sin p.1) p.2)]
  calc
    _ = ∫ p, A p ∂quarterAngleMeasure.prod quarterAngleMeasure := by
      dsimp [H,A]
      rw [integral_div,integral_add (by simpa using hip 1) (by simpa using hip (-1))]
      simp only [one_mul,neg_one_mul]
      ring
    _ = _ := quarterPair_integral A hA C hAbound

/-- Proposition 9.4's conditional signed density, written against an
arbitrary test: the two signs each have factor 1/2, and the second
quarter angle has density 2/pi. -/
lemma conditional_signed_density_test (l : ℝ) (hl : 0 < l) (hl1 : l < 1)
    (Φ : ℝ → ℝ) :
    (2/Real.pi)*(∫ ψ in (0:ℝ)..Real.pi/2,
      (Φ (twoAngleRadius l ψ)+Φ (-twoAngleRadius l ψ))/2) =
    ∫ r in l..1, (Φ r+Φ (-r))*
      (r/(Real.pi*Real.sqrt (1-r^2)*Real.sqrt (r^2-l^2))) := by
  rw [intervalIntegral.integral_div,
    conditional_radius_substitution l hl hl1 (fun r => Φ r+Φ (-r))]
  rw [show (2/Real.pi)*( (∫ r in l..1,
    (Φ r+Φ (-r))*r/(Real.sqrt (1-r^2)*Real.sqrt (r^2-l^2)))/2) =
    (1/Real.pi)*(∫ r in l..1,
    (Φ r+Φ (-r))*r/(Real.sqrt (1-r^2)*Real.sqrt (r^2-l^2))) by ring,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The conditional-density and marginal sine substitutions applied
to all bounded tests, after the fair-sign average. -/
lemma signedAngle_positive_density_test (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ r, |Φ r| ≤ C) :
    (∫ r, Φ r ∂signedAngleLaw) =
      ∫ r in (0:ℝ)..1,
        (Φ r+Φ (-r))*(r*M r/(Real.pi*Real.sqrt (1-r^2))) := by
  let Ψ := fun r : ℝ => (Φ r+Φ (-r))/2
  have hm : Measurable Ψ := by
    exact (hΦ.add (hΦ.comp (by fun_prop))).div_const 2
  have hb (r : ℝ) : |Ψ r| ≤ C := by
    dsimp [Ψ]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [abs_add_le (Φ r) (Φ (-r)),hbound r,hbound (-r)]
  rw [signedAngle_integral Φ hΦ C hbound,positive_radius_density_test Ψ hm C hC hb,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp [Ψ]
  unfold M
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end HarperSquare.EdgeSteps
