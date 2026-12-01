import HarperSquare.ProveFlow.ChannelCharts

noncomputable section
open Set Filter Metric
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

theorem r_zero_sign (u : ℂ) (hu : u ≠ 0) (hr : r u = 0) :
    u=Complex.I ∨ u= -Complex.I := by
  apply (sq_eq_sq_iff_eq_or_eq_neg).mp
  have hh := congrArg (fun z : ℂ => z*u) hr
  simp only [r,add_mul,inv_mul_cancel₀ hu,zero_mul] at hh
  rw [Complex.I_sq]
  linear_combination hh

theorem channelReconstruct_mem_regular (f : Flux) (x : ℝ) (c : Bool) (q : ℂ × ℂ)
    (hq : q ∈ channelAmbient f c) (hr : r q.1 ≠ 0) (hH : channelHamiltonian f c q = (4*x:ℂ)) :
    channelReconstruct f c q ∈ resolvedLevelSet f x := by
  let z : ℂ := if c then r q.1/q.2 else q.2/r q.1
  have hz : z ≠ 0 := by
    cases c
    · exact div_ne_zero hq.2.1 hr
    · exact div_ne_zero hr hq.2.1
  have hreturn : torusChannelCoord c q.1 z = q := by
    have hV : (torusChannelCoord c q.1 z).2 = q.2 := by
      cases c
      · change r q.1*(q.2/r q.1) = q.2
        field_simp [hr] <;> ring
      · change r q.1/(r q.1/q.2) = q.2
        field_simp [hr,hq.2.1] <;> ring
    exact Prod.ext rfl hV
  have hD : D f q.1 z = (4*x:ℂ) := by
    have hh := channelHamiltonian_torus f c q.1 z hz hr
    rw [hreturn] at hh
    exact hh.symm.trans hH
  let a : TorusLevel f x := ⟨(q.1,z),hq.1,hz,hD⟩
  apply subset_closure
  refine ⟨a,?_⟩
  have hh := channelReconstruct_torus f c q.1 z hq.1 hz hr (by rw [hreturn]; exact hq)
  rw [hreturn] at hh
  exact hh.symm

/-- Proposition 7.2, Step 3 at a channel state. The ambient Hamiltonian
preserves the trace. Away from r=0 reconstruction is an ordinary level point;
if r vanishes identically, the finite boundary fibre makes the solution
constant. Thus the local flow also preserves stationary boundary states. -/
theorem channel_local_solution (f : Flux) (x : ℝ) (c : Bool) (p : ResolvedLevel f x)
    (hp : p.val ∈ channelSource f c) :
    ∃ a : ℂ → ResolvedLevel f x, a 0 = p ∧ ∀ᶠ t in 𝓝 (0:ℂ),
      (a t).val ∈ channelSource f c ∧ HasDerivAt (fun s => channelCoord c (a s).val)
        (channelVelocity f c (channelCoord c (a t).val)) t := by
  let q := channelCoord c p.val
  have hq : q ∈ channelAmbient f c := channelCoord_mem f c p.val hp
  obtain ⟨α,hα0,hα⟩ := complex_ode_local_exists (channelVelocity f c) q
    (channelVelocity_analytic f c q hq) (channelAmbient f c) ((channelAmbient_open f c).mem_nhds hq)
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff_ball.mp hα
  have hD (t : ℂ) (ht : t ∈ ball (0:ℂ) R) : HasDerivAt α (channelVelocity f c (α t)) t := (hball t ht).2
  have hA (t : ℂ) (ht : t ∈ ball (0:ℂ) R) : α t ∈ channelAmbient f c := (hball t ht).1
  have hH := hamiltonianField_preserves
    (if c then -Complex.I/(4*f.q) else Complex.I/(4*f.q)) (channelHamiltonian f c) R hR α hD
    (fun t ht => channelHamiltonian_analytic f c (α t) (hA t ht).1 (hA t ht).2.1)
  rw [hα0,channel_trace_on_level f x c p hp] at hH
  have hHa : ∀ᶠ t in 𝓝 (0:ℂ), α t ∈ channelAmbient f c ∧ channelHamiltonian f c (α t) = (4*x:ℂ) := by
    filter_upwards [ball_mem_nhds (0:ℂ) hR] with t ht
    exact ⟨hA t ht,hH t ht⟩
  have hαa : AnalyticAt ℂ α 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hα.mono fun t ht => ht.2.differentiableAt)
  have hUa : AnalyticAt ℂ (fun t => (α t).1) 0 := analyticAt_fst.comp hαa
  have hVa : AnalyticAt ℂ (fun t => (α t).2) 0 := analyticAt_snd.comp hαa
  have hrA : AnalyticAt ℂ (fun t => r (α t).1) 0 :=
    hUa.add (hUa.inv (by simpa only [hα0] using hq.1))
  have hmem0 : channelReconstruct f c (α 0) ∈ resolvedLevelSet f x := by
    rw [hα0,channel_reconstruction_on_level f x c p hp]
    exact p.property
  have hmem : ∀ᶠ t in 𝓝 (0:ℂ), channelReconstruct f c (α t) ∈ resolvedLevelSet f x := by
    rcases hrA.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · have hUS : ∀ᶠ t in 𝓝 (0:ℂ), (α t).1 ∈ ({Complex.I,-Complex.I} : Set ℂ) := by
        filter_upwards [hzero,hHa] with t ht hαt
        rcases r_zero_sign (α t).1 hαt.1.1 ht with h | h
        · exact Set.mem_insert_iff.mpr (Or.inl h)
        · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h))
      have hUc := analytic_finite_germ_locally_constant (fun t => (α t).1) hUa
        {Complex.I,-Complex.I} ((Set.finite_singleton (-Complex.I)).insert Complex.I) hUS
      have hrq : r q.1 = 0 := by simpa only [hα0] using hzero.self_of_nhds
      have hVS : ∀ᶠ t in 𝓝 (0:ℂ), (α t).2 ∈ {v | channelHamiltonian f c (q.1,v) = (4*x:ℂ)} := by
        filter_upwards [hUc,hHa] with t ht hαt
        have hu : (α t).1 = q.1 := by simpa only [hα0] using ht
        change channelHamiltonian f c (q.1,(α t).2) = (4*x:ℂ)
        rw [← hu]
        exact hαt.2
      have hVc := analytic_finite_germ_locally_constant (fun t => (α t).2) hVa _
        (channel_boundary_finite_fiber f c q.1 (4*x) hrq) hVS
      filter_upwards [hUc,hVc] with t hu hv
      have hαt : α t = α 0 := Prod.ext hu hv
      rw [hαt]
      exact hmem0
    · have hmemNE : ∀ᶠ t in 𝓝[≠] (0:ℂ), channelReconstruct f c (α t) ∈ resolvedLevelSet f x := by
        filter_upwards [hne,hHa.filter_mono nhdsWithin_le_nhds] with t ht hαt
        exact channelReconstruct_mem_regular f x c (α t) hαt.1 ht hαt.2
      rw [← nhdsNE_sup_pure (0:ℂ),Filter.eventually_sup]
      exact ⟨hmemNE,by simpa only [Filter.eventually_pure] using hmem0⟩
  exact lift_reconstructed_local_solution (resolvedLevelSet f x) (channelSource f c) (channelAmbient f c)
    (channelCoord c) (channelReconstruct f c) (channelVelocity f c)
    (fun q _ => channelCoord_reconstruct f c q) (channelReconstruct_source f c) p hp
    (channel_reconstruction_on_level f x c p hp) α hα0 hα hmem

def channelGermChart (f : Flux) (x : ℝ) (c : Bool) : GermChart (ResolvedLevel f x) :=
  germChartOfLocalSolutions 2 pairCoordinates {p | p.val ∈ channelSource f c}
    ((channelSource_open f c).preimage continuous_subtype_val) (fun p => channelCoord c p.val)
    (channel_embedding f x c) (channelAmbient f c) (channelAmbient_open f c)
    (by rintro q ⟨p,hp,rfl⟩; exact channelCoord_mem f c p.val hp)
    (channelVelocity f c) (fun q hq => channelVelocity_analytic f c q hq)
    (fun p hp => channel_local_solution f x c p hp)

end HarperSquare.ProveFlow
