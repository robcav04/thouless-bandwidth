import HarperSquare.EllipticTools
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.FoldProofs

theorem density_support (h : ℝ → ℝ) (hz : ∀ x, 1 ≤ |x| → h x = 0) :
    densityMeasure h closedBandᶜ = 0 := by
  have hm : MeasurableSet closedBandᶜ := measurableSet_Icc.compl
  rw [densityMeasure, withDensity_apply _ hm]
  calc
    _ = ∫⁻ x in closedBandᶜ, (0 : ℝ≥0∞) := by
      apply setLIntegral_congr_fun hm
      intro x hx
      have hnot : ¬ |x| ≤ 1 := fun h => hx (abs_le.mp h)
      simp only [hz x (le_of_lt (lt_of_not_ge hnot)), ENNReal.ofReal_zero]
    _ = 0 := by simp

theorem reference_positive (x : ℝ) (hx : x ∈ band) : 0 < M x := by
  have hc := elliptic_integrand_continuous x (abs_lt.mpr hx)
  have hi := hc.intervalIntegrable (μ := volume) 0 (Real.pi/2)
  have hp : 0 < ∫ ψ in (0:ℝ)..Real.pi/2, (delta x ψ)⁻¹ := by
    apply intervalIntegral.intervalIntegral_pos_of_pos hi _ Real.pi_div_two_pos
    intro ψ
    apply inv_pos.mpr
    apply Real.sqrt_pos.mpr
    have hsin : Real.sin ψ^2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.cos ψ)]
    have hx2 := (sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)
    change 0 < 1-x^2*Real.sin ψ^2
    nlinarith [mul_le_mul_of_nonneg_left hsin (sq_nonneg x)]
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) hp

end HarperSquare.FoldProofs
