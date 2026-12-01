import HarperSquare.ProveFlow.StopCharts
import HarperSquare.ProveFlow.StopBounds
import HarperSquare.ProveFlow.LocalLift

noncomputable section
open Set Filter Metric
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

theorem resolved_stopped_sign (q : StopAmbient) (hq : q ∈ stopAmbientDomain)
    (hzero : q.1 = 0) (hF : stopConstraint q = 0) :
    q.2.1=Complex.I ∨ q.2.1= -Complex.I := by
  have hz : q.2.1+q.2.1⁻¹ = 0 := by
    simpa only [stopConstraint,hzero,zero_mul,zero_pow (by norm_num : 2 ≠ 0),
      add_zero,zero_div,zero_sub,neg_eq_zero] using hF
  apply (sq_eq_sq_iff_eq_or_eq_neg).mp
  have hh := congrArg (fun z : ℂ => z*q.2.1) hz
  simp only [add_mul,inv_mul_cancel₀ hq.1,zero_mul] at hh
  rw [Complex.I_sq]
  linear_combination hh

theorem resolved_stopped_velocity_nonzero (f : Flux) (x : ℝ) (hx : |x| < 1)
    (q : StopAmbient) (hq : q ∈ stopAmbientDomain) (hzero : q.1 = 0)
    (hF : stopConstraint q = 0) (hT : StopProofs.resolvedTrace f q = (4*x:ℂ)) :
    (resolvedStopVelocity f q).1 ≠ 0 := by
  have hs := resolved_stopped_sign q hq hzero hF
  change StopProofs.resolvedTrace f (q.1,q.2.1,q.2.2) = (4*x:ℂ) at hT
  rw [hzero,StopProofs.resolvedTrace_zero f q.2.1 q.2.2 hs] at hT
  obtain ⟨e,he,hlevel⟩ := complex_level_root_real f x hx q.2.2 hT
  change (resolvedStopVelocity f (q.1,q.2.1,q.2.2)).1 ≠ 0
  rw [hzero,he]
  exact resolvedStopVelocity_stop_nonzero f x e hx hlevel q.2.1 hs

theorem resolved_stop_constraint_energy (q : StopAmbient) (hq : q ∈ stopAmbientDomain)
    (hvn : q.1 ≠ 0) (hF : stopConstraint q = 0) :
    q.2.2 = r q.1⁻¹*(q.2.1+q.2.1⁻¹) := by
  have hh : q.1*q.2.2/(1+q.1^2) = q.2.1+q.2.1⁻¹ := sub_eq_zero.mp hF
  have hm := (div_eq_iff hq.2).mp hh
  simp only [r,inv_inv]
  field_simp [hvn,hq.1] at hm ⊢
  linear_combination hm

theorem stopInfinityReconstruct_mem_regular (f : Flux) (x : ℝ) (q : StopAmbient)
    (hq : q ∈ stopAmbientDomain) (hvn : q.1 ≠ 0) (hF : stopConstraint q = 0)
    (hT : StopProofs.resolvedTrace f q = (4*x:ℂ)) :
    stopInfinityReconstruct f q ∈ resolvedLevelSet f x := by
  have he := resolved_stop_constraint_energy q hq hvn hF
  have hD : D f q.1⁻¹ q.2.1 = (4*x:ℂ) := by
    rw [StopProofs.D_resolvedTrace f q.1⁻¹ q.2.1 (inv_ne_zero hvn) hq.1]
    simpa only [inv_inv,← he] using hT
  let a : TorusLevel f x := ⟨(q.1⁻¹,q.2.1),inv_ne_zero hvn,hq.1,hD⟩
  apply subset_closure
  refine ⟨a,?_⟩
  have hr := stopInfinityReconstruct_torus f q.1⁻¹ q.2.1 (inv_ne_zero hvn) hq.1
    (by simpa only [inv_inv] using hq.2)
  simp only [inv_inv,← he] at hr
  exact hr.symm

/-- Proposition 7.2, Step 1: every resolved stopped state has a holomorphic
solution. The two first integrals stay fixed; its reciprocal momentum is
nonzero off the central time, since its stopped velocity is nonzero. -/
theorem resolved_stop_local_solution (f : Flux) (x : ℝ) (hx : |x| < 1)
    (q : StopAmbient) (hq : q ∈ stopAmbientDomain) (hF : stopConstraint q = 0)
    (hT : StopProofs.resolvedTrace f q = (4*x:ℂ)) :
    ∃ α : ℂ → StopAmbient, α 0 = q ∧
      (∀ᶠ t in 𝓝 (0:ℂ), α t ∈ stopAmbientDomain ∧ stopConstraint (α t) = 0 ∧
        StopProofs.resolvedTrace f (α t) = (4*x:ℂ) ∧
        HasDerivAt α (resolvedStopVelocity f (α t)) t) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ), (α t).1 ≠ 0) := by
  obtain ⟨α,hα0,hα⟩ := complex_ode_local_exists (resolvedStopVelocity f) q
    (resolvedStopVelocity_analytic f q hq.1 hq.2) stopAmbientDomain
    (stopAmbientDomain_open.mem_nhds hq)
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff_ball.mp hα
  have hD (t : ℂ) (ht : t ∈ ball (0:ℂ) R) :
      HasDerivAt α (resolvedStopVelocity f (α t)) t := (hball t ht).2
  have hW (t : ℂ) (ht : t ∈ ball (0:ℂ) R) : α t ∈ stopAmbientDomain := (hball t ht).1
  have hFα := resolved_stop_preserves_constraint f R hR α hD
    (fun t ht => (hW t ht).1) (fun t ht => (hW t ht).2)
  have hTα := resolved_stop_preserves_trace f R hR α hD
  rw [hα0] at hFα hTα
  have hDV : HasDerivAt (fun t => (α t).1) (resolvedStopVelocity f q).1 0 := by
    have hh : HasDerivAt (fun t => (α t).1) (resolvedStopVelocity f (α 0)).1 0 :=
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt 0
        (hD 0 (mem_ball_self hR))
    simpa only [hα0] using hh
  have hne : ∀ᶠ t in 𝓝[≠] (0:ℂ), (α t).1 ≠ 0 := by
    by_cases hzero : q.1 = 0
    · exact hDV.eventually_ne (resolved_stopped_velocity_nonzero f x hx q hq hzero hF hT)
    · exact (hDV.continuousAt.eventually_ne (by simpa only [hα0] using hzero)).filter_mono nhdsWithin_le_nhds
  refine ⟨α,hα0,?_,hne⟩
  filter_upwards [ball_mem_nhds (0:ℂ) hR] with t ht
  exact ⟨hW t ht,(hFα t ht).trans hF,(hTα t ht).trans hT,hD t ht⟩

theorem stopInfinity_local_solution (f : Flux) (x : ℝ) (hx : |x| < 1)
    (p : ResolvedLevel f x) (hp : p.val ∈ stopInfinitySource) :
    ∃ a : ℂ → ResolvedLevel f x, a 0 = p ∧ ∀ᶠ t in 𝓝 (0:ℂ),
      (a t).val ∈ stopInfinitySource ∧
        HasDerivAt (fun s => stopInfinityCoord (a s).val)
          (resolvedStopVelocity f (stopInfinityCoord (a t).val)) t := by
  obtain ⟨α,hα0,hα,hne⟩ := resolved_stop_local_solution f x hx (stopInfinityCoord p.val)
    (stopInfinityCoord_mem p.val hp) (stopInfinity_constraint_on_level f x p hp)
    (stopInfinity_trace_on_level f x p hp)
  have hmemNE : ∀ᶠ t in 𝓝[≠] (0:ℂ), stopInfinityReconstruct f (α t) ∈ resolvedLevelSet f x := by
    filter_upwards [hne,hα.filter_mono nhdsWithin_le_nhds] with t ht hαt
    exact stopInfinityReconstruct_mem_regular f x (α t) hαt.1 ht hαt.2.1 hαt.2.2.1
  have hmem0 : stopInfinityReconstruct f (α 0) ∈ resolvedLevelSet f x := by
    rw [hα0,stopInfinity_reconstruction_on_level f x p hp]
    exact p.property
  have hmem : ∀ᶠ t in 𝓝 (0:ℂ), stopInfinityReconstruct f (α t) ∈ resolvedLevelSet f x := by
    rw [← nhdsNE_sup_pure (0:ℂ),Filter.eventually_sup]
    exact ⟨hmemNE,by simpa only [Filter.eventually_pure] using hmem0⟩
  exact lift_reconstructed_local_solution (resolvedLevelSet f x) stopInfinitySource stopAmbientDomain
    stopInfinityCoord (stopInfinityReconstruct f) (resolvedStopVelocity f)
    (stopInfinityCoord_reconstruct f) (stopInfinityReconstruct_source f) p hp
    (stopInfinity_reconstruction_on_level f x p hp) α hα0
    (hα.mono fun t ht => ⟨ht.1,ht.2.2.2⟩) hmem

def stopInfinityGermChart (f : Flux) (x : ℝ) (hx : |x| < 1) : GermChart (ResolvedLevel f x) :=
  germChartOfLocalSolutions 3 tripleCoordinates {p | p.val ∈ stopInfinitySource}
    (stopInfinitySource_open.preimage continuous_subtype_val)
    (fun p => stopInfinityCoord p.val) (stopInfinity_embedding f x)
    stopAmbientDomain stopAmbientDomain_open
    (by rintro q ⟨p,hp,rfl⟩; exact stopInfinityCoord_mem p.val hp)
    (resolvedStopVelocity f) (fun q hq => resolvedStopVelocity_analytic f q hq.1 hq.2)
    (fun p hp => stopInfinity_local_solution f x hx p hp)

theorem resolved_stop_local_solution_neg (f : Flux) (x : ℝ) (hx : |x| < 1)
    (q : StopAmbient) (hq : q ∈ stopAmbientDomain) (hF : stopConstraint q = 0)
    (hT : StopProofs.resolvedTrace f q = (4*x:ℂ)) :
    ∃ α : ℂ → StopAmbient, α 0 = q ∧
      (∀ᶠ t in 𝓝 (0:ℂ), α t ∈ stopAmbientDomain ∧ stopConstraint (α t) = 0 ∧
        StopProofs.resolvedTrace f (α t) = (4*x:ℂ) ∧
        HasDerivAt α (-resolvedStopVelocity f (α t)) t) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ), (α t).1 ≠ 0) := by
  obtain ⟨α,hα0,hα,hne⟩ := resolved_stop_local_solution f x hx q hq hF hT
  have hneg : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0:ℂ))
  have hnegNE : Tendsto (fun t : ℂ => -t) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hneg.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [mem_compl_iff,mem_singleton_iff,neg_ne_zero] using ht
  refine ⟨fun t => α (-t),by simpa only [neg_zero] using hα0,?_,hnegNE.eventually hne⟩
  filter_upwards [hneg.eventually hα] with t ht
  refine ⟨ht.1,ht.2.1,ht.2.2.1,?_⟩
  simpa only [Function.comp_def,neg_one_smul] using
    ht.2.2.2.scomp (h := fun t : ℂ => -t) t (hasDerivAt_id t).neg

end HarperSquare.ProveFlow
