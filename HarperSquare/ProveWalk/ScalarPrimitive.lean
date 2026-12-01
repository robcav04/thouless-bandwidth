import HarperSquare.ProveWalk.ScalarTimeChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Lemma 6.4(i): the primitive of the holomorphic dual
time differential is a local homeomorphism, with holomorphic inverse.
This is the time coordinate used by the local translation charts. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set Metric
namespace HarperSquare.ProveWalk

lemma analytic_dual_primitive (V : ℂ → ℂ) (z : ℂ)
    (hV : AnalyticAt ℂ V z) (hV0 : V z ≠ 0) :
    ∃ P : ℂ → ℂ, P z = 0 ∧ AnalyticAt ℂ P z ∧
      ∀ᶠ w in 𝓝 z, HasDerivAt P ((V w)⁻¹) w := by
  obtain ⟨r,hr,hI⟩ := (hV.inv hV0).exists_ball_analyticOnNhd
  obtain ⟨P,hP0,hP⟩ := hI.differentiableOn.isExactOn_ball.with_val_at z (0:ℂ)
  have hPa : AnalyticAt ℂ P z :=
    (show DifferentiableOn ℂ P (ball z r) from fun w hw =>
      (hP w hw).differentiableAt.differentiableWithinAt).analyticAt
        (isOpen_ball.mem_nhds (mem_ball_self hr))
  refine ⟨P,hP0,hPa,?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
  exact hP w hw

lemma scalar_time_homeomorph (V : ℂ → ℂ) (z : ℂ)
    (hV : AnalyticAt ℂ V z) (hV0 : V z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ e z = 0 ∧
      (∀ᶠ w in 𝓝 z, HasDerivAt e ((V w)⁻¹) w) ∧ AnalyticAt ℂ e.symm 0 := by
  obtain ⟨P,hP0,hPa,hPd⟩ := analytic_dual_primitive V z hV hV0
  have hd : HasStrictDerivAt P ((V z)⁻¹) z := by
    rw [← hPd.self_of_nhds.deriv]
    exact hPa.hasStrictDerivAt
  have hd' := hd.hasStrictFDerivAt_equiv (inv_ne_zero hV0)
  let e := hd'.toOpenPartialHomeomorph P
  refine ⟨e,hd'.mem_toOpenPartialHomeomorph_source,hP0,hPd,?_⟩
  have hi := analytic_inverse_complex P z _ hPa hd'
  simpa only [hP0] using hi

end HarperSquare.ProveWalk
