import HarperSquare.ProveWalk.AnalyticRoots
import Mathlib.Analysis.Calculus.MeanValue

/-! Lemma 6.4(i): integrating derivative one identifies
two elapsed-time coordinates up to their initial additive constant.
This is the local uniqueness statement for their time translations. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set Metric
namespace HarperSquare.ProveWalk

lemma local_translation_of_derivative_one (F : ℂ → ℂ) (t₀ : ℂ)
    (h : ∀ᶠ t in 𝓝 t₀, HasDerivAt F 1 t) :
    F =ᶠ[𝓝 t₀] (fun t => F t₀+(t-t₀)) := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp h
  let G : ℂ → ℂ := fun t => F t₀+(t-t₀)
  have hG : ∀ t, HasDerivAt G 1 t := by
    intro t
    simpa only [G,sub_zero] using! ((hasDerivAt_id t).sub_const t₀).const_add (F t₀)
  have hf : DifferentiableOn ℂ F (ball t₀ r) :=
    fun t ht => (hball ht).differentiableAt.differentiableWithinAt
  have hg : DifferentiableOn ℂ G (ball t₀ r) :=
    fun t _ => (hG t).differentiableAt.differentiableWithinAt
  have heq : EqOn F G (ball t₀ r) := isOpen_ball.eqOn_of_deriv_eq
    (convex_ball t₀ r).isPreconnected hf hg
    (fun t ht => (hball ht).deriv.trans (hG t).deriv.symm)
    (mem_ball_self hr) (by simp [G])
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with t ht
  exact heq ht

end HarperSquare.ProveWalk
