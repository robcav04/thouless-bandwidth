import HarperSquare.ProveWalk.FlowTransitivity
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Proposition 6.5, Step 3: local scalar elapsed-time
coordinates make each complex-flow orbit open. On the connected
one-site curve this allows every image vertex to be joined to one
common physical base point. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set Metric
namespace HarperSquare.ProveWalk

lemma flow_open_orbits_of_time_charts {X : Type*} [TopologicalSpace X]
    (Φ : Preprint.GlobalComplexFlow X)
    (hchart : ∀ q : X, ∃ e : OpenPartialHomeomorph X ℂ, q ∈ e.source ∧
      (fun t : ℂ => Φ.act t q) =ᶠ[𝓝 (0:ℂ)] (fun t => e.symm (e q+t))) :
    ∀ p, IsOpen (range (fun t => Φ.act t p)) := by
  intro p
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨s,hs⟩ := hq
  change Φ.act s p = q at hs
  obtain ⟨e,hqe,he⟩ := hchart q
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  let U := e.source ∩ e ⁻¹' ball (e q) r
  have hU : IsOpen U := e.isOpen_inter_preimage isOpen_ball
  have hqU : q ∈ U := ⟨hqe,mem_ball_self hr⟩
  apply Filter.mem_of_superset (hU.mem_nhds hqU)
  intro y hy
  let τ := e y-e q
  have hτ : τ ∈ ball (0:ℂ) r := by
    have hyBall : e y ∈ ball (e q) r := hy.2
    simpa only [τ,mem_ball,dist_eq_norm,sub_zero] using hyBall
  have hadv : Φ.act τ q = y := by
    have htime : Φ.act τ q = e.symm (e q+τ) := hball hτ
    rw [htime]
    rw [show e q+τ = e y by dsimp [τ]; ring]
    exact e.left_inv hy.1
  refine ⟨τ+s,?_⟩
  change Φ.act (τ+s) p = y
  rw [Φ.add,hs,hadv]

end HarperSquare.ProveWalk
