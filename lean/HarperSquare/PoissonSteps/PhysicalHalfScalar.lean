import HarperSquare.PoissonSteps.PhysicalHalfGerm

/-! Example 7.4: the inverse quartic equation on the actual orbit.
Differentiate on its dense torus and continue the meromorphic identity. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology
namespace HarperSquare.PoissonSteps
open Preprint

theorem physical_reciprocal_derivatives (c : ℂ → ℂ) (hc : MeromorphicOn c univ)
    (t : ℂ) (ha : AnalyticAt ℂ c t) (hn : c t ≠ 0) :
    let H := ExampleProofs.normalizedInverse c
    AnalyticAt ℂ H t ∧ H t=(c t)⁻¹ ∧
      deriv H t= -deriv c t/(c t)^2 ∧
      deriv (deriv H) t = 2*(deriv c t)^2/(c t)^3-deriv (deriv c) t/(c t)^2 := by
  let H := ExampleProofs.normalizedInverse c
  have he : H =ᶠ[𝓝 t] (fun v => (c v)⁻¹) := by
    filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually_ne hn] with v hv hnv
    exact ExampleProofs.normalizedInverse_regular_value c hc v hv hnv
  have hd : deriv H =ᶠ[𝓝 t] (fun v => -deriv c v/(c v)^2) := by
    filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually_ne hn,
      eventually_eventually_nhds.mpr he] with v hv hnv hev
    have hev' : H =ᶠ[𝓝 v] (fun s => (c s)⁻¹) := hev
    rw [hev'.deriv_eq]
    exact (hv.differentiableAt.hasDerivAt.inv hnv).deriv
  refine ⟨ExampleProofs.normalizedInverse_regular_analytic c hc t ha hn,he.eq_of_nhds,
    hd.eq_of_nhds,?_⟩
  rw [hd.deriv_eq]
  have h := (ha.deriv.differentiableAt.hasDerivAt.neg).div
    (ha.differentiableAt.hasDerivAt.pow 2) (pow_ne_zero 2 hn)
  change HasDerivAt (fun v : ℂ => -deriv c v/(c v)^2) _ t at h
  rw [h.deriv]
  simp only [Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [hn]
  ring

theorem physical_half_scalar {f : Flux} (hq : f.q=2)
    (hP : P f=Polynomial.X^2-Polynomial.C 4)
    (hD : ∀ u z : ℂ, D f u z=(u+u⁻¹)^2*(z^2+z⁻¹^2)+2*(u^2-u⁻¹^2))
    (x : ℝ) (hx : 0 < |x| ∧ |x|<1) :
    ∃ T : ℂ → ℂ, MeromorphicNFOn T univ ∧ AnalyticAt ℂ T 0 ∧ T 0=0 ∧
      HasDerivAt T 1 0 ∧
      ∀ t, AnalyticAt ℂ T t → deriv (deriv T) t=
        ((2-x^2:ℝ):ℂ)*T t+2*((1-x^2:ℝ):ℂ)*T t^3 := by
  obtain ⟨Γ,hinit⟩ := physical_half_germ hq hP x hx
  let s : ℂ := Real.sqrt (1+x)
  let c : ℂ → ℂ := fun t => s*Γ.u t
  let T := ExampleProofs.normalizedInverse c
  have hTn : MeromorphicNFOn T univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hs : s≠0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hx.2).1])).ne'
  have hs2 : s^2=1+(x:ℂ) := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt (show 0≤1+x by linarith [(abs_lt.mp hx.2).1])
  have hcm : MeromorphicOn c univ := by
    intro t ht; exact analyticAt_const.meromorphicAt.mul (Γ.u_meromorphic.meromorphicOn t ht)
  have hTm := ExampleProofs.normalizedInverse_meromorphic c
  have hR : MeromorphicOn (fun t => ((2-x^2:ℝ):ℂ)*T t+2*((1-x^2:ℝ):ℂ)*T t^3) univ := by
    intro t ht; have hh := hTm t ht; fun_prop
  have he : deriv (deriv T) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun t => ((2-x^2:ℝ):ℂ)*T t+2*((1-x^2:ℝ):ℂ)*T t^3) := by
    filter_upwards [Γ.torus_dense 0] with t ht
    have hΓ := Γ.equation t ht.1 ht.2.1 ht.2.2.2.1 ht.2.2.2.2
    have hvel := two_velocity hq hD _ _ ht.1 ht.2.1
    have henergy := two_energy_algebra hq hD _ _ _ ht.1 ht.2.1 hΓ.1
    have hacc := two_orbit_acceleration hq hD x Γ t ht.1 ht.2.1 ht.2.2.2.1 ht.2.2.2.2
    have hdu : deriv Γ.u t=twoUVelocity (Γ.u t) (Γ.z t) := by
      simpa only [hvel] using hΓ.2.1.deriv
    have hdc : deriv c t=s*deriv Γ.u t := deriv_const_mul_field s
    have hddc : deriv (deriv c) t=s*deriv (deriv Γ.u) t := by
      rw [show deriv c=(fun t => s*deriv Γ.u t) from funext fun t => deriv_const_mul_field s]
      exact deriv_const_mul_field s
    have hh := physical_reciprocal_derivatives c hcm t
      (analyticAt_const.mul ht.2.2.2.1) (mul_ne_zero hs ht.1)
    have hval : T t=(c t)⁻¹ := hh.2.1
    change deriv (deriv T) t=_
    rw [hh.2.2.2,hval,hdc,hddc,hacc,hdu,mul_pow,henergy]
    dsimp [c]
    push_cast
    field_simp [hs,ht.1]
    ring_nf
    linear_combination (2*(1-(x:ℂ)))*hs2
  refine ⟨T,hTn,hinit.1,hinit.2.1,hinit.2.2,?_⟩
  intro t ht
  exact ExampleProofs.regular_identity _ _ t
    (ProveWalk.meromorphic_germ_global _ _ hTm.deriv.deriv hR he t)
    ht.deriv.deriv ((analyticAt_const.mul ht).add (analyticAt_const.mul (ht.pow 3)))

end HarperSquare.PoissonSteps

