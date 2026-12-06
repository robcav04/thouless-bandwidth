import HarperSquare.PoissonSteps.CircleAssembly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Example 7.4, end of the first paragraph: push forward the positive
elapsed-time measure over two turns to the printed single-turn measure. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HarperSquare.PoissonSteps

theorem elapsed_pushforward_test (w W : ℝ → ℂ) (σ : ℝ → ℝ) (L T : ℝ)
    (hw : Continuous w) (hW : Continuous W) (hσ : Continuous σ)
    (hWp : Function.Periodic W L) (hσp : Function.Periodic σ L)
    (hT : (∫ a in (0:ℝ)..(2*L), σ a)=T)
    (hmatch : ∀ a, w (∫ b in (0:ℝ)..a, σ b)=W a)
    (Φ : ℂ → ℝ) (hΦ : Continuous Φ) :
    (2*Real.pi)⁻¹*(∫ t in (0:ℝ)..T, Φ (w t)) =
      (2*Real.pi)⁻¹*(∫ a in (0:ℝ)..L, Φ (W a)*(2*σ a)) := by
  let τ : ℝ → ℝ := fun a => ∫ b in (0:ℝ)..a, σ b
  have hτ : ∀ a, HasDerivAt τ (σ a) a := fun a =>
    intervalIntegral.integral_hasDerivAt_right (hσ.intervalIntegrable 0 a) hσ.stronglyMeasurable.stronglyMeasurableAtFilter hσ.continuousAt
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 2*L)
    (fun a _ => hτ a) hσ.continuousOn (hΦ.comp hw)
  have hsub' : (∫ a in (0:ℝ)..(2*L), Φ (W a)*σ a) = ∫ t in (0:ℝ)..T, Φ (w t) := by
    simpa only [Function.comp_apply,τ,intervalIntegral.integral_same,hT,hmatch] using hsub
  let F : ℝ → ℝ := fun a => Φ (W a)*σ a
  have hFc : Continuous F := (hΦ.comp hW).mul hσ
  have hFp : Function.Periodic F L := fun a => by dsimp [F]; rw [hWp a,hσp a]
  have hsecond : (∫ a in L..(2*L), F a) = ∫ a in (0:ℝ)..L, F a := by
    convert! hFp.intervalIntegral_add_eq L 0 using 1 <;> congr 1 <;> ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hFc.intervalIntegrable 0 L) (hFc.intervalIntegrable L (2*L))
  rw [hsecond] at hsplit
  rw [← hsub']
  congr 1
  calc
    (∫ a in (0:ℝ)..(2*L), Φ (W a)*σ a) = 2*(∫ a in (0:ℝ)..L, F a) := by
      change (∫ a in (0:ℝ)..(2*L), F a)=_
      linarith [hsplit]
    _ = ∫ a in (0:ℝ)..L, Φ (W a)*(2*σ a) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro a ha
      dsimp [F]
      ring

end HarperSquare.PoissonSteps
