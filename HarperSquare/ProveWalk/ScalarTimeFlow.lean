import HarperSquare.ProveWalk.TranslationCharts
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Lemma 6.4(i): a scalar elapsed-time coordinate
gives an actual FlowChart of dimension one with constant velocity
one. Its local flow is the chart inverse of time translation. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

def scalarVectorHomeomorph : ℂ ≃ₜ (Fin 1 → ℂ) where
  toFun := fun z _ => z
  invFun := fun v => v 0
  left_inv := fun _ => rfl
  right_inv := by
    intro v
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
  continuous_toFun := continuous_pi (fun _ => continuous_id)
  continuous_invFun := continuous_apply 0

def scalarTimeFlowChart {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) (outside : X) (houtside : outside ∉ e.source) :
    Preprint.FlowChart X :=
  translationFlowChart (e.trans scalarVectorHomeomorph.toOpenPartialHomeomorph) outside
    (fun h => houtside h.1) (fun _ => 1)

lemma scalar_time_flow_source {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) (outside : X) (houtside : outside ∉ e.source) (p : X) :
    p ∈ (scalarTimeFlowChart e outside houtside).source ↔ p ∈ e.source := by
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h,trivial⟩

lemma scalar_time_flow_germ {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) (outside : X) (houtside : outside ∉ e.source)
    (p : X) (hp : p ∈ e.source) :
    (fun t : ℂ => (scalarTimeFlowChart e outside houtside).localFlow t p) =ᶠ[𝓝 (0:ℂ)]
      (fun t => e.symm (e p+t)) := by
  let E := e.trans scalarVectorHomeomorph.toOpenPartialHomeomorph
  let v : Fin 1 → ℂ := fun _ => 1
  have hpE : p ∈ E.source := ⟨hp,trivial⟩
  have hC : ContinuousAt (fun t : ℂ => E p+t • v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hT : Tendsto (fun t : ℂ => E p+t • v) (𝓝 (0:ℂ)) (𝓝 (E p)) := by
    simpa only [zero_smul,add_zero] using hC.tendsto
  have hnear : ∀ᶠ t in 𝓝 (0:ℂ), E p+t • v ∈ E.target := hT.eventually
    (show ∀ᶠ z in 𝓝 (E p), z ∈ E.target from E.open_target.mem_nhds (E.map_source hpE))
  change (fun t : ℂ => chartTranslation E outside v t p) =ᶠ[𝓝 (0:ℂ)] _
  filter_upwards [hnear] with t ht
  rw [chartTranslation_of_mem E outside v t p hpE ht]
  change e.symm ((E p+t • v) 0) = e.symm (e p+t)
  congr 1
  change e p+t*1 = e p+t
  ring

end HarperSquare.ProveWalk
