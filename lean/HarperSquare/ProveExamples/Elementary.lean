import HarperSquare.Examples
import HarperSquare.WalkSteps.HalfAngleIntegral
import Mathlib.Analysis.Analytic.Order

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.ProveExamples

/-- Example 3.3: the tangent half-angle integral after a quarter-turn shift. -/
theorem sine_integral (b : ℝ) (hb : |b| < 1) :
    (∫ t in (0:ℝ)..2*Real.pi, (1-b*Real.sin t)⁻¹) =
      2*Real.pi/Real.sqrt (1-b^2) := by
  let f : ℝ → ℝ := fun t => (1-b*Real.cos t)⁻¹
  have hp : Function.Periodic f (2*Real.pi) := by
    intro t
    simp [f, Real.cos_add_two_pi]
  have hs (t : ℝ) : (1-b*Real.sin t)⁻¹ = f (t+(-Real.pi/2)) := by
    simp [f, show -Real.pi/2 = -(Real.pi/2) by ring, Real.cos_add]
  simp_rw [hs]
  rw [intervalIntegral.integral_comp_add_right]
  have hshift := hp.intervalIntegral_add_eq (-Real.pi/2) 0
  simp only [zero_add] at hshift
  rw [zero_add, show 2*Real.pi+-Real.pi/2 = -Real.pi/2+2*Real.pi by ring, hshift]
  -- Example 3.3: after the quarter-turn shift, use tan(alpha/2).
  exact WalkSteps.cosine_kernel_half_angle b hb

/-- Analytic Taylor remainders, used only to turn the preprint's computed
coefficients into its stated big-O assertions. -/
theorem taylor_remainder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ℝ → F) (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    Asymptotics.IsBigO (𝓝 (0:ℝ))
      (fun x => f x-∑ i ∈ Finset.range n, x^i • taylor f i)
      (fun x : ℝ => x^n) := by
  obtain ⟨g, hg, he⟩ := hf.exists_eventuallyEq_sum_add_pow_mul n
  have hb : Asymptotics.IsBigO (𝓝 (0:ℝ)) g (fun _ : ℝ => (1:ℝ)) :=
    hg.continuousAt.isBigO_one ℝ
  have hh := (Asymptotics.isBigO_refl (fun x : ℝ => x^n) (𝓝 0)).smul hb
  apply hh.congr' _ (Filter.Eventually.of_forall (fun x => mul_one (x^n)))
  filter_upwards [he] with x hx
  rw [hx]
  have ht : (∑ i ∈ Finset.range n, (x^i/(i.factorial:ℝ)) • iteratedDeriv i f 0) =
      ∑ i ∈ Finset.range n, x^i • taylor f i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [taylor, div_eq_mul_inv, smul_smul]
  rw [ht, add_sub_cancel_left]

end HarperSquare.ProveExamples
