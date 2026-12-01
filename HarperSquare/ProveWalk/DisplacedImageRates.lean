import HarperSquare.ProveWalk.ComplexBranchFlow
import HarperSquare.ProveWalk.ProvidedTimeForms
import HarperSquare.ProveWalk.NodeNeighborhoods

/-! Proposition 6.5, Steps 1--2: along the actual displaced
source turn, the sum of the actual image-curve time integrands is 2q
times the holomorphically continued physical branch speed. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

lemma displaced_image_time_rates {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (branch : Fin f.q) (h k : ℝ)
    (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η a b : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : NodeImagePacket f (shiftedSource S branch h k) η a b)
    (τp τm : Fin (2*f.q-1) → TimePair →ₗ[ℂ] ℂ)
    (hdual : ∀ i, τp i (Preprint.flowVelocity freeFlux
        (a i (shiftedSource S branch h k),b i (shiftedSource S branch h k))) = 1 ∧
      τm i (Preprint.flowVelocity freeFlux
        (-a i (shiftedSource S branch h k),-b i (shiftedSource S branch h k))) = 1) :
    (∑ i, (τp i (deriv (fun s : ℝ =>
        (a i (shiftedSource S branch h s),b i (shiftedSource S branch h s))) k)+
      τm i (deriv (fun s : ℝ =>
        (-a i (shiftedSource S branch h s),-b i (shiftedSource S branch h s))) k))) =
      2*(f.q:ℂ)*S.speed branch ((k:ℂ)+h*Complex.I) := by
  let γ : ℝ → TimePair := shiftedSource S branch h
  let p := γ k
  let c := S.speed branch ((k:ℂ)+h*Complex.I)
  let v : TimePair := c • Preprint.flowVelocity f p
  have hγ : HasDerivAt γ v k := S.shifted_velocity ht branch h k hw hh
  have him : (((k:ℂ)+h*Complex.I)).im ≠ 0 := by simpa using hh
  have hθ : Dtheta f p.1 p.2 ≠ 0 := S.complex_Dtheta_ne_zero ht branch _ hw him
  have hregular : levelDifferential f p ≠ 0 := (flow_regular_of_Dtheta f p hpacket.1 hθ).1
  have hrates := node_flow_rates_of_duals f p hpacket.1 hregular η hpacket.2.1 a b hpacket.2.2
    τp τm hdual c
  have hderp : ∀ i, deriv (fun s => (a i (γ s),b i (γ s))) k =
      nodeDifferential (a i) (b i) p v := by
    intro i
    exact (analytic_node_curve_derivative (a i) (b i) γ k v
      (hpacket.2.2 i).1 (hpacket.2.2 i).2.1 hγ).deriv
  have hderm : ∀ i, deriv (fun s => (-a i (γ s),-b i (γ s))) k =
      nodeDifferential (fun s => -a i s) (fun s => -b i s) p v := by
    intro i
    exact (analytic_node_curve_derivative (fun s => -a i s) (fun s => -b i s) γ k v
      (hpacket.2.2 i).1.neg (hpacket.2.2 i).2.1.neg hγ).deriv
  change (∑ i, (τp i (deriv (fun s => (a i (γ s),b i (γ s))) k)+
    τm i (deriv (fun s => (-a i (γ s),-b i (γ s))) k))) = _
  simp_rw [hderp,hderm]
  exact hrates

end HarperSquare.ProveWalk
