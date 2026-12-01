import HarperSquare.ProveSiteRes.Transfer
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

def height (t : ℝ) : ℝ := (2*Real.pi)⁻¹ *
  ∫ φ in (-Real.pi)..Real.pi, growth (t-2*Real.cos φ)

theorem growth_even (u : ℝ) : growth (-u) = growth u := by
  simp only [growth,abs_neg,neg_div,neg_sq]

theorem height_continuous : Continuous height := by
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact growth_continuous.comp (by fun_prop)

theorem height_even (t : ℝ) : height (-t) = height t := by
  let F : ℝ → ℝ := fun φ => growth (t-2*Real.cos φ)
  have hp : Function.Periodic F (2*Real.pi) := by
    intro φ
    simp [F,Real.cos_add_two_pi]
  have he (φ : ℝ) : growth (-t-2*Real.cos φ) = F (φ+Real.pi) := by
    dsimp [F]
    rw [Real.cos_add_pi]
    have harg : -t-2*Real.cos φ = -(t-2*(-Real.cos φ)) := by ring
    rw [harg,growth_even]
  unfold height
  simp_rw [he]
  congr 1
  rw [intervalIntegral.integral_comp_add_right]
  have h1 : -Real.pi+Real.pi = (0:ℝ) := by ring
  have h2 : Real.pi+Real.pi = 2*Real.pi := by ring
  rw [h1,h2]
  have hh := hp.intervalIntegral_add_eq (-Real.pi) 0
  simpa only [zero_add,show -Real.pi+2*Real.pi = Real.pi by ring] using hh.symm

theorem height_zero : height 0 = 0 := by
  have he (φ : ℝ) : growth (0-2*Real.cos φ) = 0 := by
    have hb : |0-2*Real.cos φ| ≤ 2 := by
      simpa only [zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_one]
        using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (by norm_num : (0:ℝ) ≤ 2)
    rw [growth,if_neg (not_lt.mpr hb)]
  simp only [height,he,intervalIntegral.integral_zero,mul_zero]

end HarperSquare.ProveSiteRes
