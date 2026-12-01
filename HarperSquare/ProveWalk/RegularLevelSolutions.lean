import HarperSquare.ProveWalk.FlowAnalytic
import HarperSquare.ProveWalk.RegularFlow
import HarperSquare.ProveWalk.ScalarTimeChart

/-! Proposition 7.3 Step 1: a regular affine level point
supplies a moving elapsed-time germ. Use the implicit level graph and
integrate its nonvanishing first-coordinate velocity; tangency then fixes
the second-coordinate velocity. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma level_curve_velocity_of_first (f : Flux) (γ : ℂ → TimePair) (t : ℂ)
    (ha : AnalyticAt ℂ γ t) (hp : (γ t).1 ≠ 0 ∧ (γ t).2 ≠ 0)
    (hlevel : (fun s => D f (γ s).1 (γ s).2) =ᶠ[𝓝 t] (fun _ => D f (γ t).1 (γ t).2))
    (hfirst : HasDerivAt (fun s => (γ s).1) (Preprint.flowVelocity f (γ t)).1 t)
    (hV : (Preprint.flowVelocity f (γ t)).1 ≠ 0) :
    HasDerivAt γ (Preprint.flowVelocity f (γ t)) t := by
  have hγ := ha.differentiableAt.hasDerivAt
  have hD := (D_joint_analytic f (γ t) hp).differentiableAt.hasFDerivAt.comp_hasDerivAt t hγ
  have hzero := (hD.congr_of_eventuallyEq hlevel.symm).unique (hasDerivAt_const t (D f (γ t).1 (γ t).2))
  have htan : levelDifferential f (γ t) (deriv γ t) = 0 := by
    change (1/4:ℂ)*fderiv ℂ (fun p : TimePair => D f p.1 p.2) (γ t) (deriv γ t) = 0
    rw [hzero,mul_zero]
  have hα2 : levelDifferential f (γ t) (0,1) ≠ 0 := by
    intro hz
    apply hV
    rw [← hamiltonianVelocity_eq_flow f (γ t) hp]
    simp [hamiltonianVelocity,hz]
  have hf := ((hasFDerivAt_fst (𝕜 := ℂ) (p := γ t)).comp_hasDerivAt t hγ).unique hfirst
  have he := tangent_vector_of_first (levelDifferential f (γ t)) (deriv γ t)
    (Preprint.flowVelocity f (γ t)) 1 htan (levelDifferential_flow_tangent f (γ t) hp) hα2
    (by simpa only [one_mul] using! hf)
  rw [he,one_smul] at hγ
  exact hγ

lemma regular_level_germ (f : Flux) (x : ℝ) (p : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hlevel : D f p.1 p.2 = (4*x:ℂ))
    (hθ : Dtheta f p.1 p.2 ≠ 0) :
    ∃ germ : Preprint.LevelGerm f x,
      germ.u 0 = p.1 ∧ germ.z 0 = p.2 ∧ AnalyticAt ℂ germ.u 0 ∧ AnalyticAt ℂ germ.z 0 := by
  let A : TimePair → ℂ := fun s => D f s.1 s.2-(4*x:ℂ)
  have hAa : AnalyticAt ℂ A (p.1,p.2) := (D_joint_analytic f p hp).sub analyticAt_const
  have hAd : HasDerivAt (fun z => A (p.1,z)) (deriv (D f p.1) p.2) p.2 :=
    ((RowProofs.D_analytic f p.1 p.2 hp.2).differentiableAt.hasDerivAt).sub_const _
  have hDz : deriv (D f p.1) p.2 ≠ 0 := by
    intro he
    apply hθ
    simp [Dtheta,he]
  obtain ⟨Z,hZ0,hZa,hZlevel,hZuniq⟩ := analytic_simple_root_complex A p.1 p.2
    (deriv (D f p.1) p.2) hAa (by simp [A,hlevel]) hAd hDz
  let V : ℂ → ℂ := fun u => (Preprint.flowVelocity f (u,Z u)).1
  have hPa : AnalyticAt ℂ (fun u : ℂ => (u,Z u)) p.1 := analyticAt_id.prod hZa
  have hVP : AnalyticAt ℂ (Preprint.flowVelocity f) (p.1,Z p.1) := by
    rw [hZ0]
    exact flowVelocity_analytic f p hp
  have hVPair : AnalyticAt ℂ (fun u : ℂ => Preprint.flowVelocity f (u,Z u)) p.1 :=
    AnalyticAt.comp (f := fun u : ℂ => (u,Z u)) (g := Preprint.flowVelocity f) (x := p.1) hVP hPa
  have hVa : AnalyticAt ℂ V p.1 := analyticAt_fst.comp hVPair
  have hV0 : V p.1 ≠ 0 := by
    change (Preprint.flowVelocity f (p.1,Z p.1)).1 ≠ 0
    rw [hZ0]
    exact (flow_regular_of_Dtheta f p hp hθ).2.2
  obtain ⟨U,hU0,hUa,hUd⟩ := analytic_scalar_time_chart V p.1 hVa hV0
  let γ : ℂ → TimePair := fun t => (U t,Z (U t))
  have hUt : Tendsto U (𝓝 (0:ℂ)) (𝓝 p.1) := by simpa only [hU0] using hUa.continuousAt.tendsto
  have hZUa : AnalyticAt ℂ (fun t => Z (U t)) 0 := by
    apply AnalyticAt.comp (f := U) (g := Z) (x := 0)
    · simpa only [hU0] using hZa
    · exact hUa
  have hγa : AnalyticAt ℂ γ 0 := hUa.prod hZUa
  have hγ0 : γ 0 = p := by apply Prod.ext; exact hU0; change Z (U 0) = p.2; rw [hU0,hZ0]
  have hγlevel : (fun t => D f (γ t).1 (γ t).2) =ᶠ[𝓝 (0:ℂ)] (fun _ => (4*x:ℂ)) := by
    filter_upwards [hUt.eventually hZlevel] with t ht
    exact sub_eq_zero.mp ht
  have hunit : ∀ᶠ t in 𝓝 (0:ℂ), (γ t).1 ≠ 0 ∧ (γ t).2 ≠ 0 := by
    have hu0 : (γ 0).1 ≠ 0 := by rw [hγ0]; exact hp.1
    have hz0 : (γ 0).2 ≠ 0 := by rw [hγ0]; exact hp.2
    exact (analyticAt_fst.comp hγa).continuousAt.eventually_ne hu0 |>.and
      ((analyticAt_snd.comp hγa).continuousAt.eventually_ne hz0)
  have hVγa : AnalyticAt ℂ (fun t => (Preprint.flowVelocity f (γ t)).1) 0 := by
    have hVγ : AnalyticAt ℂ (Preprint.flowVelocity f) (γ 0) := by rw [hγ0]; exact flowVelocity_analytic f p hp
    exact analyticAt_fst.comp (hVγ.comp hγa)
  have hVγ0 : (Preprint.flowVelocity f (γ 0)).1 ≠ 0 := by rw [hγ0]; exact (flow_regular_of_Dtheta f p hp hθ).2.2
  have hγd : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt γ (Preprint.flowVelocity f (γ t)) t := by
    filter_upwards [hγa.eventually_analyticAt,hunit,hUd,hVγa.continuousAt.eventually_ne hVγ0,
      eventually_eventually_nhds.mpr hγlevel] with t hta htunit htUd htV htlevel
    apply level_curve_velocity_of_first f γ t hta htunit
    · have he : (fun s => D f (γ s).1 (γ s).2) =ᶠ[𝓝 t] (fun _ => (4*x:ℂ)) := htlevel
      exact he.trans (Filter.Eventually.of_forall (fun _ => he.eq_of_nhds.symm))
    · exact htUd
    · exact htV
  let germ : Preprint.LevelGerm f x := {
    u := U
    z := fun t => Z (U t)
    u_meromorphic := hUa.meromorphicAt
    z_meromorphic := hZUa.meromorphicAt
    regular := by
      filter_upwards [hunit.filter_mono nhdsWithin_le_nhds,hγa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
        hγlevel.filter_mono nhdsWithin_le_nhds,hγd.filter_mono nhdsWithin_le_nhds] with t htu hta htl htd
      refine ⟨htu.1,htu.2,analyticAt_fst.comp hta,analyticAt_snd.comp hta,htl,?_,?_⟩
      · exact (hasFDerivAt_fst (𝕜 := ℂ) (p := γ t)).comp_hasDerivAt t htd
      · exact (hasFDerivAt_snd (𝕜 := ℂ) (p := γ t)).comp_hasDerivAt t htd
    moving := by
      have hD0 : HasDerivAt U (V p.1) 0 := by simpa only [hU0] using hUd.self_of_nhds
      rintro ⟨a,b,he⟩
      have hne : ∀ᶠ t in 𝓝[≠] (0:ℂ), U t ≠ a := hD0.eventually_ne hV0
      obtain ⟨t,ht,htne⟩ := (he.and hne).exists
      exact htne (congrArg Prod.fst ht) }
  exact ⟨germ,hU0,by change Z (U 0) = p.2; rw [hU0,hZ0],hUa,hZUa⟩

end HarperSquare.ProveWalk
