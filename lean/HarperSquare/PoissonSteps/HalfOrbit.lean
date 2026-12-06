import HarperSquare.PoissonSteps.AffineOrbit
import HarperSquare.PoissonSteps.ScalarContinuation
import HarperSquare.ProveWalk.RegularFixedGerms
import HarperSquare.ProveWalk.FixedPhysicalStrip

/-! Example 7.4: the actual complete half-flux orbit, normalized at the
turning point. Translating its origin by i Kperp gives the physical
normalization used in the printed imaginary descent. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology ComplexConjugate
namespace HarperSquare.PoissonSteps
open Preprint

structure HalfTurningOrbit (x : ℝ) where
  orbit : CompleteLevelOrbit halfFlux x
  ua : AnalyticAt ℂ orbit.u 0
  za : AnalyticAt ℂ orbit.z 0
  u0 : orbit.u 0=Complex.I/(Real.sqrt (1+x):ℂ)
  z0 : orbit.z 0=Complex.I

theorem exists_half_turning_orbit (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    Nonempty (HalfTurningOrbit x) := by
  have hs : (Real.sqrt (1+x):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hx.2).1])).ne'
  have hdata := half_turning_point x hx.2
  obtain ⟨Γ,hua,hza,hu0,hz0⟩ := complete_affine_orbit halfFlux x hx
    (Complex.I/(Real.sqrt (1+x):ℂ),Complex.I)
    ⟨div_ne_zero Complex.I_ne_zero hs,Complex.I_ne_zero⟩ hdata.1
    (by
      rw [hdata.2]
      change -(1+(x:ℂ)) ≠ 0
      apply neg_ne_zero.mpr
      exact_mod_cast (show (1+x:ℝ) ≠ 0 by linarith [(abs_lt.mp hx.2).1]))
  exact ⟨⟨Γ,hua,hza,hu0,hz0⟩⟩

def HalfTurningOrbit.c {x : ℝ} (O : HalfTurningOrbit x) : ℂ → ℂ :=
  fun t => (Real.sqrt (1+x):ℂ)*O.orbit.u t

theorem HalfTurningOrbit.scalar_data {x : ℝ} (O : HalfTurningOrbit x) (hx : |x| < 1) :
    MeromorphicNFOn O.c univ ∧ AnalyticAt ℂ O.c 0 ∧ O.c 0=Complex.I ∧
      deriv O.c 0=0 ∧
      (∀ t, AnalyticAt ℂ O.c t → deriv O.c t^2=(1+O.c t^2)*(1+O.c t^2-(x:ℂ)^2)) ∧
      (∀ t, AnalyticAt ℂ O.c t → deriv (deriv O.c) t=2*O.c t^3+((2-x^2:ℝ):ℂ)*O.c t) := by
  have hs : (Real.sqrt (1+x):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hx).1])).ne'
  have hu : O.orbit.u 0 ≠ 0 := by rw [O.u0]; exact div_ne_zero Complex.I_ne_zero hs
  have hz : O.orbit.z 0 ≠ 0 := by rw [O.z0]; exact Complex.I_ne_zero
  have hEq := half_orbit_scalar_equations x hx O.orbit hu hz O.ua O.za
  have hd := (O.orbit.equation 0 hu hz O.ua O.za).2.1
  rw [O.u0,O.z0,(half_turning_point x hx).2] at hd
  refine ⟨?_,analyticAt_const.mul O.ua,?_,?_,hEq.1,hEq.2⟩
  · intro t ht
    simpa only [HalfTurningOrbit.c,Pi.smul_apply,Pi.smul_apply',smul_eq_mul] using!
      (O.orbit.u_meromorphic ht).smul_const (s := (Real.sqrt (1+x):ℂ))
  · dsimp [HalfTurningOrbit.c]; rw [O.u0]; field_simp [hs]
  · change deriv (fun t : ℂ => (Real.sqrt (1+x):ℂ)*O.orbit.u t) 0=0
    simpa only [Prod.fst,mul_zero] using! (hd.const_mul (Real.sqrt (1+x):ℂ)).deriv

theorem HalfTurningOrbit.fixed_germ {x : ℝ} (O : HalfTurningOrbit x) (hx : |x| < 1) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), (O.orbit.u (conj t),O.orbit.z (conj t)) =
      complexReflection halfFlux (O.orbit.u t,O.orbit.z t) := by
  let Γ := O.orbit
  have hs : (Real.sqrt (1+x):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hx).1])).ne'
  have hu : Γ.u 0 ≠ 0 := by rw [O.u0]; exact div_ne_zero Complex.I_ne_zero hs
  have hz : Γ.z 0 ≠ 0 := by rw [O.z0]; exact Complex.I_ne_zero
  have hd : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt (fun s => (Γ.u s,Γ.z s))
      (flowVelocity halfFlux (Γ.u t,Γ.z t)) t := by
    filter_upwards [O.ua.eventually_analyticAt,O.za.eventually_analyticAt,
      O.ua.continuousAt.eventually_ne hu,O.za.continuousAt.eventually_ne hz] with t hau haz hnu hnz
    exact (Γ.equation t hnu hnz hau haz).2.1.prodMk (Γ.equation t hnu hnz hau haz).2.2
  have hfix : complexReflection halfFlux (Γ.u 0,Γ.z 0)=(Γ.u 0,Γ.z 0) := by
    rw [O.u0,O.z0]
    simp [complexReflection,halfFlux,show ¬Odd 2 by decide,map_div,Complex.inv_I,neg_div]
  exact ProveWalk.reflected_solution_germ halfFlux (fun t => (Γ.u t,Γ.z t))
    (O.ua.prod O.za) ⟨hu,hz⟩ hd hfix

/-- The multiplier in the reciprocal cotangent chart, including its
physical pole H=0. This is just the Cayley formula in Example 7.4. -/
theorem HalfTurningOrbit.multiplier_reciprocal {x : ℝ} (O : HalfTurningOrbit x)
    (hx : |x| < 1) (t : ℂ)
    (hH : AnalyticAt ℂ (ExampleProofs.normalizedInverse O.c) t)
    (hden : 1+Complex.I*(Real.sqrt (1+x):ℂ)*ExampleProofs.normalizedInverse O.c t ≠ 0) :
    AnalyticAt ℂ O.orbit.w t ∧ O.orbit.w t=
      (1-Complex.I*(Real.sqrt (1+x):ℂ)*ExampleProofs.normalizedInverse O.c t)/
        (1+Complex.I*(Real.sqrt (1+x):ℂ)*ExampleProofs.normalizedInverse O.c t) := by
  let s : ℂ := Real.sqrt (1+x)
  let H := ExampleProofs.normalizedInverse O.c
  let W : ℂ → ℂ := fun t => (1-Complex.I*s*H t)/(1+Complex.I*s*H t)
  have hc := O.scalar_data hx
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hx).1])).ne'
  have hHm := ExampleProofs.normalizedInverse_meromorphic O.c
  have hWm : MeromorphicOn W univ := by
    intro t ht; have h := hHm t ht; dsimp [W]; fun_prop
  have he0 : O.orbit.w =ᶠ[𝓝[≠] (0:ℂ)] W := by
    filter_upwards [O.orbit.torus_dense 0] with v hv
    have hca : AnalyticAt ℂ O.c v := analyticAt_const.mul hv.2.2.2.1
    have hcn : O.c v ≠ 0 := mul_ne_zero hs hv.1
    have hHv : H v=(s*O.orbit.u v)⁻¹ :=
      ExampleProofs.normalizedInverse_regular_value O.c hc.1.meromorphicOn v hca hcn
    rw [O.orbit.multiplier v hv.2.2.2.1 hv.2.2.1]
    dsimp [W]
    rw [hHv]
    have hup : O.orbit.u v+Complex.I ≠ 0 := by
      intro h; apply hv.2.2.1; linear_combination h
    dsimp [layerMultiplier]
    field_simp [hs,hv.1,hup]
    <;> ring
  have he := ProveWalk.meromorphic_germ_global _ _ O.orbit.w_meromorphic.meromorphicOn hWm he0 t
  have hWa : AnalyticAt ℂ W t :=
    (analyticAt_const.sub ((analyticAt_const.mul analyticAt_const).mul hH)).div
      (analyticAt_const.add ((analyticAt_const.mul analyticAt_const).mul hH)) hden
  have hen := ((O.orbit.w_meromorphic (mem_univ t)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    hWa.meromorphicNFAt).mp he
  exact ⟨hWa.congr hen.symm,hen.eq_of_nhds⟩

end HarperSquare.PoissonSteps
