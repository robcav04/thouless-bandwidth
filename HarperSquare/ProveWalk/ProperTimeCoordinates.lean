import HarperSquare.ProveWalk.ProperTimeFlow

/-! Lemma 6.4(i) and Proposition 6.5, Step 3: retain
the actual scalar coordinate and unit vector field when shrinking a
time chart. These formulas identify the dual-time integrand in the
one-chart integration theorem. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

lemma proper_scalar_time_flow_coordinates {X : Type*} [TopologicalSpace X] [T2Space X] [Nontrivial X]
    (e : OpenPartialHomeomorph X ℂ) (p : X) (hp : p ∈ e.source) :
    ∃ C : Preprint.FlowChart X, p ∈ C.source ∧ C.source ⊆ e.source ∧ C.dim = 1 ∧
      (∀ q (i : Fin C.dim), C.coord q i = e q) ∧
      (∀ v (i : Fin C.dim), C.field v i = 1) ∧
      ∀ q ∈ C.source, (fun t : ℂ => C.localFlow t q) =ᶠ[𝓝 (0:ℂ)]
        (fun t => e.symm (e q+t)) := by
  obtain ⟨outside,houtside⟩ := exists_ne p
  let E := e.restrOpen ({outside}ᶜ) isOpen_compl_singleton
  have hOut : outside ∉ E.source := by
    intro h
    exact h.2 rfl
  let C := scalarTimeFlowChart E outside hOut
  have hsource : ∀ q, q ∈ C.source ↔ q ∈ E.source := scalar_time_flow_source E outside hOut
  refine ⟨C,(hsource p).mpr ⟨hp,Ne.symm houtside⟩,?_,rfl,(fun _ _ => rfl),(fun _ _ => rfl),?_⟩
  · intro q hq
    exact ((hsource q).mp hq).1
  · intro q hq
    exact scalar_time_flow_germ E outside hOut q ((hsource q).mp hq)

end HarperSquare.ProveWalk
