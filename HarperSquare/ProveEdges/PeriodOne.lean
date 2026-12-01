import HarperSquare.ProveEdges.PoleAtInfinity
import HarperSquare.EdgeSteps.EnergyPrerequisites

noncomputable section
open scoped Topology
open Polynomial Filter
namespace HarperSquare.ProveEdges

lemma period_one_polynomial (f : Flux) (hq : f.q = 1) : P f = X := by
  have hA : openPath f = 0 := by
    ext i j
    have hi : i.val = 0 := by have := i.isLt; omega
    have hj : j.val = 0 := by have := j.isLt; omega
    simp [openPath, hi, hj]
  simp [P, hA, Matrix.charpoly_zero, hq]

lemma period_one_density (f : Flux) (hq : f.q = 1) : ∀ x : ℝ, g f x = 1 := by
  intro x
  have hr : levelRoots f x = {4*x} := by
    unfold levelRoots
    rw [period_one_polynomial f hq, Polynomial.roots_X_sub_C]
    rfl
  simp [g, hr, rootWeight, period_one_polynomial f hq, hq]

/-- Both symmetric truncations in Proposition 2.3 at q=1. -/
lemma period_one_cauchy_limits (f : Flux) (hq : f.q = 1) (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun R : ℝ => (f.q:ℂ)/(Real.pi*Complex.I)*
      ∫ E in (-R)..R, ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹) atTop (𝓝 1) ∧
    Tendsto (fun R : ℝ => (Real.pi*Complex.I:ℂ)⁻¹*
      ∫ x in (-R)..R, (g f x:ℂ)/(x-z)) atTop (𝓝 1) := by
  have hz4 : 0 < (4*z).im := by
    simpa using mul_pos (by norm_num : (0:ℝ) < 4) hz
  have hfirst := (symmetric_single_pole_limit (4*z) hz4).const_mul
    ((Real.pi*Complex.I:ℂ)⁻¹)
  have hsecond := (symmetric_single_pole_limit z hz).const_mul ((Real.pi*Complex.I:ℂ)⁻¹)
  constructor
  · simpa only [hq, Nat.cast_one, one_div, period_one_polynomial f hq, eval_X,
      inv_mul_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)] using hfirst
  · simpa only [period_one_density f hq, Complex.ofReal_one, one_div,
      inv_mul_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)] using hsecond

end HarperSquare.ProveEdges
