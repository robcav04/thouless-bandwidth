import HarperSquare.ProveWalk.AnalyticRoots
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Lemma 6.4(i)--(ii): shrink an actual level chart
until its analytic graph formula is analytic throughout its target.
The coordinate and inverse functions are retained exactly. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Metric
namespace HarperSquare.ProveWalk

lemma shrink_chart_for_analytic {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) (p : X) (hp : p ∈ e.source)
    (g : ℂ → ℂ) (hg : AnalyticAt ℂ g (e p)) :
    ∃ e' : OpenPartialHomeomorph X ℂ, p ∈ e'.source ∧
      (∀ q, e' q = e q) ∧ e'.source ⊆ e.source ∧
      (∀ z, e'.symm z = e.symm z) ∧ e'.target ⊆ e.target ∧ AnalyticOnNhd ℂ g e'.target := by
  obtain ⟨r,hr,hgr⟩ := hg.exists_ball_analyticOnNhd
  let e' := e.trans (OpenPartialHomeomorph.ofSet (ball (e p) r) isOpen_ball)
  refine ⟨e',⟨hp,mem_ball_self hr⟩,(fun _ => rfl),(fun _ h => h.1),
    (fun _ => rfl),(fun _ h => h.2),?_⟩
  exact hgr.mono (fun _ h => h.1)

end HarperSquare.ProveWalk
