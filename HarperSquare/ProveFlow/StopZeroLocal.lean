import HarperSquare.ProveFlow.StoppedLocal
import HarperSquare.ProveFlow.StopZeroCharts

noncomputable section
open Set Filter
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

theorem stopZeroReconstruct_mem_regular (f : Flux) (x : ℝ) (q : StopAmbient)
    (hq : q ∈ stopAmbientDomain) (hvn : q.1 ≠ 0) (hF : stopConstraint q = 0)
    (hT : StopProofs.resolvedTrace f q = 4*((-x:ℝ):ℂ)) :
    stopZeroReconstruct f q ∈ resolvedLevelSet f x := by
  have he := resolved_stop_constraint_energy q hq hvn hF
  have hD' : D f q.1⁻¹ q.2.1 = 4*((-x:ℝ):ℂ) := by
    rw [StopProofs.D_resolvedTrace f q.1⁻¹ q.2.1 (inv_ne_zero hvn) hq.1]
    simpa only [inv_inv,← he] using hT
  have hD : D f q.1 (reciprocityPhase f/q.2.1) = (4*x:ℂ) := by
    have hh := (prop7_reciprocity f q.1⁻¹ q.2.1 (inv_ne_zero hvn) hq.1).1
    simpa only [inv_inv,hD',Complex.ofReal_neg,mul_neg,neg_neg] using hh
  have hzn : reciprocityPhase f/q.2.1 ≠ 0 := div_ne_zero (reciprocityPhase_ne_zero f) hq.1
  let a : TorusLevel f x := ⟨(q.1,reciprocityPhase f/q.2.1),hvn,hzn,hD⟩
  apply subset_closure
  refine ⟨a,?_⟩
  have hδz : reciprocityPhase f/(reciprocityPhase f/q.2.1) = q.2.1 := by
    field_simp [reciprocityPhase_ne_zero f,hq.1]
  have hr := stopZeroReconstruct_torus f q.1 (reciprocityPhase f/q.2.1) hvn hzn hq.2
  rw [hδz,← he] at hr
  exact hr.symm

theorem stopZero_local_solution (f : Flux) (x : ℝ) (hx : |x| < 1)
    (p : ResolvedLevel f x) (hp : p.val ∈ stopZeroSource) :
    ∃ a : ℂ → ResolvedLevel f x, a 0 = p ∧ ∀ᶠ t in 𝓝 (0:ℂ),
      (a t).val ∈ stopZeroSource ∧
        HasDerivAt (fun s => stopZeroCoord f (a s).val)
          (-resolvedStopVelocity f (stopZeroCoord f (a t).val)) t := by
  obtain ⟨α,hα0,hα,hne⟩ := resolved_stop_local_solution_neg f (-x) (by simpa only [abs_neg] using hx)
    (stopZeroCoord f p.val) (stopZeroCoord_mem f p.val hp) (stopZero_constraint_on_level f x p hp)
    (stopZero_trace_on_level f x p hp)
  have hmemNE : ∀ᶠ t in 𝓝[≠] (0:ℂ), stopZeroReconstruct f (α t) ∈ resolvedLevelSet f x := by
    filter_upwards [hne,hα.filter_mono nhdsWithin_le_nhds] with t ht hαt
    exact stopZeroReconstruct_mem_regular f x (α t) hαt.1 ht hαt.2.1 hαt.2.2.1
  have hmem0 : stopZeroReconstruct f (α 0) ∈ resolvedLevelSet f x := by
    rw [hα0,stopZero_reconstruction_on_level f x p hp]
    exact p.property
  have hmem : ∀ᶠ t in 𝓝 (0:ℂ), stopZeroReconstruct f (α t) ∈ resolvedLevelSet f x := by
    rw [← nhdsNE_sup_pure (0:ℂ),Filter.eventually_sup]
    exact ⟨hmemNE,by simpa only [Filter.eventually_pure] using hmem0⟩
  exact lift_reconstructed_local_solution (resolvedLevelSet f x) stopZeroSource stopAmbientDomain
    (stopZeroCoord f) (stopZeroReconstruct f) (fun q => -resolvedStopVelocity f q)
    (stopZeroCoord_reconstruct f) (stopZeroReconstruct_source f) p hp
    (stopZero_reconstruction_on_level f x p hp) α hα0
    (hα.mono fun t ht => ⟨ht.1,ht.2.2.2⟩) hmem

def stopZeroGermChart (f : Flux) (x : ℝ) (hx : |x| < 1) : GermChart (ResolvedLevel f x) :=
  germChartOfLocalSolutions 3 tripleCoordinates {p | p.val ∈ stopZeroSource}
    (stopZeroSource_open.preimage continuous_subtype_val) (fun p => stopZeroCoord f p.val)
    (stopZero_embedding f x) stopAmbientDomain stopAmbientDomain_open
    (by rintro q ⟨p,hp,rfl⟩; exact stopZeroCoord_mem f p.val hp)
    (fun q => -resolvedStopVelocity f q)
    (fun q hq => (resolvedStopVelocity_analytic f q hq.1 hq.2).neg)
    (fun p hp => stopZero_local_solution f x hx p hp)

end HarperSquare.ProveFlow
