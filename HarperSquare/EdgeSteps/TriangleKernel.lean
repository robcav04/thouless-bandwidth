import HarperSquare.EdgeSteps.AngleSubstitutions
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.EdgeSteps

def firstAngleDensity (l : ℝ) : ℝ := (Real.sqrt (1-l^2))⁻¹

def conditionalRadiusDensity (l r : ℝ) : ℝ :=
  if r ∈ Ioo l 1 then r/(Real.sqrt (1-r^2)*Real.sqrt (r^2-l^2)) else 0

lemma conditionalRadiusDensity_measurable :
    Measurable (fun p : ℝ × ℝ => conditionalRadiusDensity p.1 p.2) := by
  unfold conditionalRadiusDensity
  apply Measurable.ite (by measurability) (by fun_prop) measurable_const

lemma conditionalRadiusDensity_nonnegative (l : ℝ) (hl : 0 < l) (r : ℝ) :
    0 ≤ conditionalRadiusDensity l r := by
  unfold conditionalRadiusDensity
  split_ifs with h
  · exact div_nonneg (by linarith [h.1]) (by positivity)
  · exact le_rfl

/-- The conditional Jacobian has finite mass before the two angle
integrals are interchanged. This is the normalisation of the second
uniform quarter angle in Proposition 9.4. -/
lemma conditionalRadiusDensity_integral (l : ℝ) (hl : 0 < l) (hl1 : l < 1) :
    (∫ r, conditionalRadiusDensity l r) = Real.pi/2 := by
  have he := conditional_radius_substitution l hl hl1 (fun _ => 1)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,one_mul] at he
  have hfun : conditionalRadiusDensity l = (Ioo l 1).indicator
      (fun r : ℝ => r/(Real.sqrt (1-r^2)*Real.sqrt (r^2-l^2))) := by
    funext r
    by_cases hr : r ∈ Ioo l 1 <;> simp [conditionalRadiusDensity,hr]
  rw [hfun,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hl1.le]
  exact he.symm

lemma conditionalRadiusDensity_integrable (l : ℝ) (hl : 0 < l) (hl1 : l < 1) :
    Integrable (conditionalRadiusDensity l) := by
  by_contra hn
  have hz := integral_undef hn
  rw [conditionalRadiusDensity_integral l hl hl1] at hz
  exact Real.pi_div_two_pos.ne' hz

lemma firstAngleDensity_integrable : IntegrableOn firstAngleDensity (Ioo (0:ℝ) 1) := by
  have he := quarter_sine_substitution (fun _ => 1)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,one_mul] at he
  have hi : IntervalIntegrable firstAngleDensity volume 0 1 := by
    by_contra hn
    have hz := intervalIntegral.integral_undef hn
    change Real.pi/2 = ∫ l in (0:ℝ)..1, firstAngleDensity l at he
    rw [hz] at he
    exact Real.pi_div_two_pos.ne' he
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hi

def triangleDensity (p : ℝ × ℝ) : ℝ := firstAngleDensity p.1*conditionalRadiusDensity p.1 p.2

/-- Absolute integrability of the positive joint conditional density:
the printed conditional mass is finite and its first-angle weight is
the arcsine weight. This justifies the density-computation Fubini step. -/
lemma triangleDensity_integrable :
    Integrable triangleDensity ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) := by
  have hm : Measurable triangleDensity := by
    exact (by unfold firstAngleDensity; fun_prop : Measurable (fun p : ℝ × ℝ => firstAngleDensity p.1)).mul
      conditionalRadiusDensity_measurable
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact (conditionalRadiusDensity_integrable l hl.1 hl.2).const_mul (firstAngleDensity l)
  · apply (firstAngleDensity_integrable.const_mul (Real.pi/2)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have he : (fun r : ℝ => ‖triangleDensity (l,r)‖) =
        (fun r => firstAngleDensity l*conditionalRadiusDensity l r) := by
      funext r
      have hnonneg : 0 ≤ firstAngleDensity l*conditionalRadiusDensity l r :=
        mul_nonneg (by unfold firstAngleDensity; positivity) (conditionalRadiusDensity_nonnegative l hl.1 r)
      exact (Real.norm_eq_abs _).trans (abs_of_nonneg hnonneg)
    rw [he,integral_const_mul,conditionalRadiusDensity_integral l hl.1 hl.2]
    ring

lemma conditionalRadiusDensity_test (l : ℝ) (hl : 0 < l) (hl1 : l < 1) (Φ : ℝ → ℝ) :
    (∫ r, Φ r*conditionalRadiusDensity l r) =
      ∫ ψ in (0:ℝ)..Real.pi/2, Φ (twoAngleRadius l ψ) := by
  rw [conditional_radius_substitution l hl hl1 Φ]
  have he : (fun r => Φ r*conditionalRadiusDensity l r) =
      (Ioo l 1).indicator (fun r : ℝ => Φ r*r/(Real.sqrt (1-r^2)*Real.sqrt (r^2-l^2))) := by
    funext r
    by_cases hr : r ∈ Ioo l 1 <;> simp [conditionalRadiusDensity,hr] <;> ring
  rw [he,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hl1.le]

lemma triangleDensity_marginal (r : ℝ) :
    (∫ l in Ioo (0:ℝ) 1, triangleDensity (l,r)) =
      if r ∈ Ioo (0:ℝ) 1 then (r/Real.sqrt (1-r^2))*K r else 0 := by
  by_cases hr : r ∈ Ioo (0:ℝ) 1
  · rw [if_pos hr]
    have he : (Ioo (0:ℝ) 1).indicator (fun l => triangleDensity (l,r)) =
        (Ioo (0:ℝ) r).indicator (fun l =>
          (r/Real.sqrt (1-r^2))*(Real.sqrt (1-l^2)*Real.sqrt (r^2-l^2))⁻¹) := by
      funext l
      by_cases hl : l ∈ Ioo (0:ℝ) r
      · have hl1 : l ∈ Ioo (0:ℝ) 1 := ⟨hl.1,hl.2.trans hr.2⟩
        simp only [indicator_of_mem hl1,indicator_of_mem hl,triangleDensity,
          conditionalRadiusDensity,if_pos (show r ∈ Ioo l 1 from ⟨hl.2,hr.2⟩),firstAngleDensity]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      · by_cases hl1 : l ∈ Ioo (0:ℝ) 1
        · have hlr : ¬ r ∈ Ioo l 1 := by intro h; exact hl ⟨hl1.1,h.1⟩
          simp only [indicator_of_mem hl1,indicator_of_notMem hl,triangleDensity,
            conditionalRadiusDensity,if_neg hlr,mul_zero]
        · simp [hl1,hl]
    rw [← integral_indicator measurableSet_Ioo,he,integral_indicator measurableSet_Ioo,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr.1.le,
      intervalIntegral.integral_const_mul,marginal_sine_substitution r hr.1 hr.2]
  · rw [if_neg hr]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro l hl
    have hlr : ¬ r ∈ Ioo l 1 := by intro h; exact hr ⟨hl.1.trans h.1,h.2⟩
    simp [triangleDensity,conditionalRadiusDensity,hlr]

/-- The density-computation Fubini step of Proposition 9.4 for an
arbitrary bounded measurable test, not merely for the representation
kernel. This is what identifies the pushforward probability itself. -/
lemma positive_radius_density_test (Φ : ℝ → ℝ) (hΦ : Measurable Φ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ r : ℝ, |Φ r| ≤ C) :
    (∫ ψ₁ in (0:ℝ)..Real.pi/2, ∫ ψ₂ in (0:ℝ)..Real.pi/2,
      Φ (twoAngleRadius (Real.sin ψ₁) ψ₂)) =
        ∫ r in (0:ℝ)..1, Φ r*(r/Real.sqrt (1-r^2))*K r := by
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have hmD : Measurable triangleDensity := by
    exact (by unfold firstAngleDensity; fun_prop : Measurable (fun p : ℝ × ℝ => firstAngleDensity p.1)).mul
      conditionalRadiusDensity_measurable
  have hm : Measurable (fun p : ℝ × ℝ => Φ p.2*triangleDensity p) :=
    (hΦ.comp measurable_snd).mul hmD
  have hgood : ∀ᵐ p : ℝ × ℝ ∂μ.prod volume, p.1 ∈ Ioo (0:ℝ) 1 := by
    have hp : ∀ᵐ l : ℝ ∂μ, ∀ᵐ r : ℝ ∂volume, (l,r).1 ∈ Ioo (0:ℝ) 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      exact Eventually.of_forall (fun _ => hl)
    exact (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ∈ Ioo (0:ℝ) 1)
      (by measurability)).mpr hp
  have hi : Integrable (fun p : ℝ × ℝ => Φ p.2*triangleDensity p) (μ.prod volume) := by
    apply (triangleDensity_integrable.const_mul C).mono' hm.aestronglyMeasurable
    filter_upwards [hgood] with p hp
    have hnonneg : 0 ≤ triangleDensity p := mul_nonneg (by unfold firstAngleDensity; positivity)
      (conditionalRadiusDensity_nonnegative p.1 hp.1 p.2)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right (hbound p.2) hnonneg
  calc
    _ = ∫ l in Ioo (0:ℝ) 1, ∫ r : ℝ, Φ r*triangleDensity (l,r) := by
      rw [quarter_sine_substitution (fun l => ∫ ψ in (0:ℝ)..Real.pi/2, Φ (twoAngleRadius l ψ))]
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro l hl
      dsimp only
      have he : (fun r : ℝ => Φ r*triangleDensity (l,r)) =
          (fun r => firstAngleDensity l*(Φ r*conditionalRadiusDensity l r)) := by
        funext r
        unfold triangleDensity
        ring
      rw [he,integral_const_mul,conditionalRadiusDensity_test l hl.1 hl.2 Φ]
      unfold firstAngleDensity
      ring
    _ = ∫ r : ℝ, ∫ l in Ioo (0:ℝ) 1, Φ r*triangleDensity (l,r) := integral_integral_swap hi
    _ = ∫ r : ℝ, Φ r*(if r ∈ Ioo (0:ℝ) 1 then (r/Real.sqrt (1-r^2))*K r else 0) := by
      apply integral_congr_ae
      filter_upwards with r
      rw [integral_const_mul,triangleDensity_marginal]
    _ = _ := by
      have he : (fun r : ℝ => Φ r*(if r ∈ Ioo (0:ℝ) 1 then (r/Real.sqrt (1-r^2))*K r else 0)) =
          (Ioo (0:ℝ) 1).indicator (fun r => Φ r*(r/Real.sqrt (1-r^2))*K r) := by
        funext r
        by_cases hr : r ∈ Ioo (0:ℝ) 1 <;> simp [hr,mul_assoc]
      rw [he,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

end HarperSquare.EdgeSteps

