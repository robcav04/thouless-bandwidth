import HarperSquare.Core
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Finset MeasureTheory Set
namespace HarperSquare.LayerProofs

theorem phase_ne_zero (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_zpow (t : ℝ) (n : ℤ) : phase t^n = phase ((n:ℝ)*t) := by
  unfold phase
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem character_integral (n : ℤ) :
    (∫ t in (0:ℝ)..2*Real.pi, phase ((n:ℝ)*t)) = if n = 0 then (2*Real.pi:ℂ) else 0 := by
  by_cases hn : n = 0
  · simp [hn, phase]
  · have hc : (n:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    have he : (fun t : ℝ => phase ((n:ℝ)*t)) =
        fun t : ℝ => Complex.exp (((n:ℂ)*Complex.I)*(t:ℂ)) := by
      funext t
      unfold phase
      congr 1
      push_cast
      ring
    have hp : Complex.exp (((n:ℂ)*Complex.I)*((2*Real.pi:ℝ):ℂ)) = 1 := by
      rw [show ((n:ℂ)*Complex.I)*((2*Real.pi:ℝ):ℂ) = (n:ℂ)*(2*Real.pi*Complex.I) by
        push_cast; ring, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    push_cast at hp
    rw [he, integral_exp_mul_complex hc]
    simp [hp, hn]

end HarperSquare.LayerProofs
