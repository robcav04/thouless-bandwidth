import HarperSquare.LayerProofs.LaurentMean
import HarperSquare.Core
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import HarperSquare.LayerProofs.SignJet
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Complex MeasureTheory Set
namespace HarperSquare.LayerProofs

theorem cauchy_fourier_coefficient (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G (Metric.closedBall 0 1)) (n : ℕ) :
    (2*Real.pi:ℂ)⁻¹ * ∫ θ in (0:ℝ)..2*Real.pi,
      phase (-(n:ℝ)*θ)*G (phase θ) = complexCoeff G n := by
  have hc := hG.circleIntegral_one_div_sub_center_pow_smul (by norm_num : (0:ℝ) < 1) n
  have hparam : (∮ z in C((0:ℂ),1), (1/(z-0)^(n+1):ℂ) • G z) =
      Complex.I * ∫ θ in (0:ℝ)..2*Real.pi, phase (-(n:ℝ)*θ)*G (phase θ) := by
    unfold circleIntegral
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only
    have hp : circleMap 0 1 θ = phase θ := by simp [circleMap,phase]
    rw [deriv_circleMap,hp]
    simp only [sub_zero,smul_eq_mul,one_div]
    have he : phase (-(n:ℝ)*θ) = ((phase θ)^n)⁻¹ := by
      simpa only [Int.cast_neg,Int.cast_natCast,zpow_neg,zpow_natCast] using
        (phase_zpow θ (-(n:ℤ))).symm
    rw [he,pow_succ]
    field_simp [phase_ne_zero θ]
  rw [hparam] at hc
  simp only [smul_eq_mul] at hc
  have hf : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  unfold complexCoeff
  apply (mul_left_cancel₀ Complex.I_ne_zero)
  calc
    Complex.I*((2*Real.pi:ℂ)⁻¹ * ∫ θ in (0:ℝ)..2*Real.pi,
        phase (-(n:ℝ)*θ)*G (phase θ)) = (2*Real.pi:ℂ)⁻¹ *
          (Complex.I*∫ θ in (0:ℝ)..2*Real.pi, phase (-(n:ℝ)*θ)*G (phase θ)) := by ring
    _ = (2*Real.pi:ℂ)⁻¹*((2*Real.pi*Complex.I/(n.factorial:ℂ))*iteratedDeriv n G 0) := by rw [hc]
    _ = Complex.I*(iteratedDeriv n G 0/(n.factorial:ℂ)) := by
      field_simp [Real.pi_ne_zero]

theorem cauchy_positive_mean_zero (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G (Metric.closedBall 0 1)) (n : ℕ) (hn : 0 < n) :
    (2*Real.pi:ℂ)⁻¹ * ∫ θ in (0:ℝ)..2*Real.pi,
      phase ((n:ℝ)*θ)*G (phase θ) = 0 := by
  have hh : DifferentiableOn ℂ (fun z => z^n*G z) (Metric.closedBall 0 1) :=
    (differentiableOn_id.pow n).mul hG
  have hc := cauchy_fourier_coefficient (fun z => z^n*G z) hh 0
  simp only [Nat.cast_zero,neg_zero,zero_mul,show phase 0 = 1 by simp [phase],one_mul] at hc
  have hp (θ : ℝ) : (phase θ)^n = phase ((n:ℝ)*θ) := by
    simpa only [zpow_natCast,Int.cast_natCast] using phase_zpow θ (n:ℤ)
  simp_rw [hp] at hc
  simpa only [complexCoeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    zero_pow (Nat.ne_of_gt hn),zero_mul] using hc

end HarperSquare.LayerProofs
