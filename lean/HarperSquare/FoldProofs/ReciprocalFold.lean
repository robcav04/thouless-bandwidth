import HarperSquare.FoldProofs.ExteriorFinite

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem reciprocal_density_integrable (G : ℝ → ℝ)
    (hi : IntegrableOn (fun y => exteriorWeight y*G y) exterior) :
    Integrable (fun lam : ℝ => if 0 < |lam| ∧ |lam| < 1 then
      G (1/lam)/(Real.pi*Real.sqrt (1-lam^2)) else 0) := by
  classical
  let S : Set ℝ := {lam : ℝ | 0 < |lam| ∧ |lam| < 1}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul hS
    (f := fun lam : ℝ => lam⁻¹) (f' := fun lam => -(lam^2)⁻¹)
    (fun lam hlam => (hasDerivAt_inv (abs_pos.mp hlam.1)).hasDerivWithinAt)
    (fun a _ b _ hab => inv_injective hab) (fun y => exteriorWeight y*G y)
  rw [show (fun lam : ℝ => lam⁻¹) '' S = exterior from reciprocal_band_image] at hh
  have hj := (hh.mp hi).const_mul Real.pi⁻¹
  have hk : IntegrableOn (fun lam : ℝ => G (1/lam)/(Real.pi*Real.sqrt (1-lam^2))) S := by
    apply hj.congr
    filter_upwards [ae_restrict_mem hS] with lam hl
    simp only [smul_eq_mul]
    calc
      _ = Real.pi⁻¹*(|(-(lam^2)⁻¹)| * exteriorWeight lam⁻¹)*G lam⁻¹ := by ring
      _ = _ := by
        rw [reciprocal_exteriorWeight lam hl]
        simp only [one_div, div_eq_mul_inv, mul_inv_rev]
        ring
  have he : (fun lam : ℝ => if 0 < |lam| ∧ |lam| < 1 then
      G (1/lam)/(Real.pi*Real.sqrt (1-lam^2)) else 0) =
      S.indicator (fun lam => G (1/lam)/(Real.pi*Real.sqrt (1-lam^2))) := by
    funext lam
    simp only [S, indicator_apply, mem_setOf_eq]
  rw [he]
  exact (integrable_indicator_iff hS).mpr hk

end HarperSquare.FoldProofs
