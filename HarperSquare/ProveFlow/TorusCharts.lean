import HarperSquare.ProveFlow.StopCharts
import HarperSquare.ProveFlow.HamiltonianCharts
import HarperSquare.ProveFlow.LocalLift

/-! Proposition 7.2, Step 3: the original ambient torus chart, including
stationary points, is preserved by the holomorphic Hamiltonian ODE. -/
noncomputable section
open Set Filter Metric
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

def torusCoord (p : ResolvedState) : ℂ × ℂ := (sphereValue (p 0),sphereValue (p 1))
def torusSource : Set ResolvedState := {p |
  p 0 ≠ ∞ ∧ p 1 ≠ ∞ ∧ sphereValue (p 0) ≠ 0 ∧ sphereValue (p 1) ≠ 0}
def torusAmbient : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}
def torusReconstruct (f : Flux) (p : ℂ × ℂ) : ResolvedState := levelState f p.1 p.2
def torusVelocity (f : Flux) : (ℂ × ℂ) → ℂ × ℂ :=
  hamiltonianField (Complex.I/(4*f.q)) (torusHamiltonian f)

theorem torusCoord_continuousAt (p : ResolvedState) (hp : p ∈ torusSource) :
    ContinuousAt torusCoord p := by
  have h0 : Continuous (fun q : ResolvedState => q 0) := continuous_apply 0
  have h1 : Continuous (fun q : ResolvedState => q 1) := continuous_apply 1
  exact ((sphereValue_continuousAt _ hp.1).comp_of_eq h0.continuousAt rfl).prodMk
    ((sphereValue_continuousAt _ hp.2.1).comp_of_eq h1.continuousAt rfl)

theorem torusSource_open : IsOpen torusSource := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hc0 : Continuous (fun q : ResolvedState => q 0) := continuous_apply 0
  have hc1 : Continuous (fun q : ResolvedState => q 1) := continuous_apply 1
  have hu := (sphereValue_continuousAt _ hp.1).comp_of_eq hc0.continuousAt rfl
  have hz := (sphereValue_continuousAt _ hp.2.1).comp_of_eq hc1.continuousAt rfl
  filter_upwards [hc0.continuousAt.eventually_ne hp.1,hc1.continuousAt.eventually_ne hp.2.1,
    hu.eventually_ne hp.2.2.1,hz.eventually_ne hp.2.2.2] with q h0 h1 hu hz
  exact ⟨h0,h1,hu,hz⟩

theorem torusAmbient_open : IsOpen torusAmbient :=
  (isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_ne_fun continuous_snd continuous_const)

theorem torusCoord_mem (p : ResolvedState) (hp : p ∈ torusSource) : torusCoord p ∈ torusAmbient :=
  ⟨hp.2.2.1,hp.2.2.2⟩

theorem torusReconstruct_continuousOn (f : Flux) : ContinuousOn (torusReconstruct f) torusAmbient := by
  have hu : ContinuousOn (fun p : ℂ × ℂ => p.1) torusAmbient := continuous_fst.continuousOn
  have hz : ContinuousOn (fun p : ℂ × ℂ => p.2) torusAmbient := continuous_snd.continuousOn
  have hr : ContinuousOn (fun p : ℂ × ℂ => r p.1) torusAmbient :=
    hu.add (hu.inv₀ (fun p hp => hp.1))
  have hs : Continuous ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe.continuous
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact hs.continuousOn.comp hu (fun _ _ => mem_univ _)
  · exact hs.continuousOn.comp hz (fun _ _ => mem_univ _)
  · exact hs.continuousOn.comp (hu.mul ((hz.pow 2).add continuousOn_const)) (fun _ _ => mem_univ _)
  · exact hs.continuousOn.comp (((hz.pow 2).add continuousOn_const).div hu (fun p hp => hp.1))
      (fun _ _ => mem_univ _)
  · exact hs.continuousOn.comp (hr.div hz (fun p hp => hp.2)) (fun _ _ => mem_univ _)
  · exact hs.continuousOn.comp (hr.mul hz) (fun _ _ => mem_univ _)

theorem torusCoord_reconstruct (f : Flux) (p : ℂ × ℂ) : torusCoord (torusReconstruct f p) = p := rfl

theorem torusReconstruct_source (f : Flux) (p : ℂ × ℂ) (hp : p ∈ torusAmbient) :
    torusReconstruct f p ∈ torusSource :=
  ⟨OnePoint.coe_ne_infty p.1,OnePoint.coe_ne_infty p.2,hp.1,hp.2⟩

theorem torus_reconstruction_on_level (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val ∈ torusSource) : torusReconstruct f (torusCoord p.val) = p.val := by
  apply Eq.symm
  apply reconstruction_on_closure
    (range (fun a : TorusLevel f x => levelState f a.val.1 a.val.2))
    torusSource torusSource_open torusCoord (torusReconstruct f) id
    (heq := ?_) (p := p.val) p.property hp (torusCoord_continuousAt p.val hp)
    (torusReconstruct_continuousOn f |>.continuousAt
      (torusAmbient_open.mem_nhds (torusCoord_mem p.val hp))) continuousAt_id
  intro q hq hqU
  obtain ⟨a,rfl⟩ := hq
  rfl

theorem torus_trace_on_level (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val ∈ torusSource) : torusHamiltonian f (torusCoord p.val) = (4*x:ℂ) := by
  apply Eq.symm
  apply reconstruction_on_closure
    (range (fun a : TorusLevel f x => levelState f a.val.1 a.val.2))
    torusSource torusSource_open torusCoord (torusHamiltonian f) (fun _ => (4*x:ℂ))
    (heq := ?_) (p := p.val) p.property hp (torusCoord_continuousAt p.val hp)
    ((torusHamiltonian_analytic f _ (torusCoord_mem p.val hp).1
      (torusCoord_mem p.val hp).2).continuousAt) continuousAt_const
  intro q hq hqU
  obtain ⟨a,rfl⟩ := hq
  exact a.property.2.2.symm

theorem torus_embedding (f : Flux) (x : ℝ) : Topology.IsEmbedding
    (fun p : {p : ResolvedLevel f x | p.val ∈ torusSource} => torusCoord p.val.val) := by
  have hc : Continuous (fun p : {p : ResolvedLevel f x | p.val ∈ torusSource} => torusCoord p.val.val) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hi : Continuous (fun q : {p : ResolvedLevel f x | p.val ∈ torusSource} => q.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (torusCoord_continuousAt p.val.val p.property).comp_of_eq hi.continuousAt rfl
  exact embedding_of_reconstruction_on
    (fun p : {p : ResolvedLevel f x | p.val ∈ torusSource} => p.val.val)
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
    (fun p => torusCoord p.val.val) (torusReconstruct f) torusAmbient hc
    (fun p => torusCoord_mem p.val.val p.property) (torusReconstruct_continuousOn f)
    (fun p => torus_reconstruction_on_level f x p.val p.property)

theorem torusVelocity_analytic (f : Flux) (p : ℂ × ℂ) (hp : p ∈ torusAmbient) :
    AnalyticAt ℂ (torusVelocity f) p :=
  hamiltonianField_analytic _ _ p (torusHamiltonian_analytic f p hp.1 hp.2)

theorem torus_local_solution (f : Flux) (x : ℝ) (p : ResolvedLevel f x) (hp : p.val ∈ torusSource) :
    ∃ a : ℂ → ResolvedLevel f x, a 0 = p ∧ ∀ᶠ t in 𝓝 (0:ℂ), (a t).val ∈ torusSource ∧
      HasDerivAt (fun s => torusCoord (a s).val) (torusVelocity f (torusCoord (a t).val)) t := by
  let q := torusCoord p.val
  have hq : q ∈ torusAmbient := torusCoord_mem p.val hp
  obtain ⟨α,hα0,hα⟩ := complex_ode_local_exists (torusVelocity f) q (torusVelocity_analytic f q hq)
    torusAmbient (torusAmbient_open.mem_nhds hq)
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff_ball.mp hα
  have hD (t : ℂ) (ht : t ∈ ball (0:ℂ) R) : HasDerivAt α (torusVelocity f (α t)) t := (hball t ht).2
  have hA (t : ℂ) (ht : t ∈ ball (0:ℂ) R) : α t ∈ torusAmbient := (hball t ht).1
  have hlevel := hamiltonianField_preserves (Complex.I/(4*f.q)) (torusHamiltonian f) R hR α hD
    (fun t ht => torusHamiltonian_analytic f (α t) (hA t ht).1 (hA t ht).2)
  rw [hα0,torus_trace_on_level f x p hp] at hlevel
  have hmem : ∀ᶠ t in 𝓝 (0:ℂ), torusReconstruct f (α t) ∈ resolvedLevelSet f x := by
    filter_upwards [ball_mem_nhds (0:ℂ) hR] with t ht
    apply subset_closure
    exact ⟨⟨α t,(hA t ht).1,(hA t ht).2,hlevel t ht⟩,rfl⟩
  exact lift_reconstructed_local_solution (resolvedLevelSet f x) torusSource torusAmbient torusCoord
    (torusReconstruct f) (torusVelocity f) (fun q _ => torusCoord_reconstruct f q)
    (torusReconstruct_source f) p hp (torus_reconstruction_on_level f x p hp) α hα0 hα hmem

def torusGermChart (f : Flux) (x : ℝ) : GermChart (ResolvedLevel f x) :=
  germChartOfLocalSolutions 2 pairCoordinates {p | p.val ∈ torusSource}
    (torusSource_open.preimage continuous_subtype_val) (fun p => torusCoord p.val) (torus_embedding f x)
    torusAmbient torusAmbient_open (by rintro q ⟨p,hp,rfl⟩; exact torusCoord_mem p.val hp)
    (torusVelocity f) (fun q hq => torusVelocity_analytic f q hq) (fun p hp => torus_local_solution f x p hp)

end HarperSquare.ProveFlow
