import HarperSquare.FoldProofs.ReciprocalFold

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

def reciprocalDensity (G : ℝ → ℝ) (lam : ℝ) : ℝ :=
  if 0 < |lam| ∧ |lam| < 1 then G (1/lam)/(Real.pi*Real.sqrt (1-lam^2)) else 0

theorem reciprocalDensity_nonneg (G : ℝ → ℝ) (hG : ∀ x, 0 ≤ G x) (lam : ℝ) :
    0 ≤ reciprocalDensity G lam := by
  unfold reciprocalDensity
  split_ifs
  · exact div_nonneg (hG _) (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))
  · exact le_rfl

theorem reciprocalDensity_measurable (G : ℝ → ℝ) (hG : Measurable G) :
    Measurable (reciprocalDensity G) := by
  unfold reciprocalDensity
  apply Measurable.ite (by measurability)
    ((hG.comp (by fun_prop)).div (by fun_prop)) measurable_const

theorem reciprocal_density_test (G : ℝ → ℝ) (hG : Measurable G) (hn : ∀ x, 0 ≤ G x)
    (φ : ℝ → ℝ) :
    (∫ lam, φ lam ∂densityMeasure (reciprocalDensity G)) =
      Real.pi⁻¹*∫ s in exterior, φ (1/s)*exteriorWeight s*G s := by
  classical
  let S : Set ℝ := {lam | 0 < |lam| ∧ |lam| < 1}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  have hd : (∫ lam, φ lam ∂densityMeasure (reciprocalDensity G)) =
      ∫ lam, reciprocalDensity G lam*φ lam := by
    rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul
      (reciprocalDensity_measurable G hG).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (reciprocalDensity_nonneg G hn _), smul_eq_mul]
  rw [hd]
  have he : (fun lam => reciprocalDensity G lam*φ lam)=
      S.indicator (fun lam => G (1/lam)/(Real.pi*Real.sqrt (1-lam^2))*φ lam) := by
    funext lam
    by_cases hl : lam ∈ S <;> simp [reciprocalDensity, S, indicator_apply] at hl ⊢ <;> aesop
  rw [he, integral_indicator hS]
  have hj := integral_image_eq_integral_abs_deriv_smul hS
    (f := fun lam : ℝ => lam⁻¹) (f' := fun lam => -(lam^2)⁻¹)
    (fun lam hlam => (hasDerivAt_inv (abs_pos.mp hlam.1)).hasDerivWithinAt)
    (fun a _ b _ hab => inv_injective hab)
    (fun s => φ (1/s)*exteriorWeight s*G s)
  rw [show (fun lam : ℝ => lam⁻¹) '' S=exterior from reciprocal_band_image] at hj
  rw [hj, ← integral_const_mul]
  apply setIntegral_congr_fun hS
  intro lam hl
  simp only [smul_eq_mul, one_div,inv_inv]
  calc
    G lam⁻¹/(Real.pi*Real.sqrt (1-lam^2))*φ lam =
      Real.pi⁻¹*φ lam*((Real.sqrt (1-lam^2))⁻¹)*G lam⁻¹ := by ring
    _ = _ := by rw [← reciprocal_exteriorWeight lam hl]; ring

end HarperSquare.FoldProofs
