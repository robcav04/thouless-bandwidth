import HarperSquare.PoissonSteps.HalfAlgebra
import HarperSquare.ProveWalk.MeromorphicGermBridge

/-! Example 7.4, translation paragraph: differentiate the cotangent
coordinate of the actual half-flux elapsed-time orbit. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology
namespace HarperSquare.PoissonSteps
open Preprint

theorem half_energy_algebra (u z x : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (he : D halfFlux u z = 4*x) :
    halfUVelocity u z ^ 2 = (1+x)*u^4+(2-x^2)*u^2+1-x := by
  have hx : x = D halfFlux u z/4 := by linear_combination -he/4
  rw [hx,prop5a_cleared_trace]
  dsimp [halfUVelocity,r]
  field_simp [hu,hz]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem half_acceleration_algebra (u z x : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (he : D halfFlux u z = 4*x) :
    Complex.I/4 *
      ((halfUVelocity u z*(u+u⁻¹)^2 +
        u*(2*(u+u⁻¹)*(1-u⁻¹^2)*halfUVelocity u z))*(z^2-z⁻¹^2) +
        u*(u+u⁻¹)^2*((2*z+2*z⁻¹^3)*halfZVelocity u z)) =
      2*(1+x)*u^3+(2-x^2)*u := by
  have hx : x = D halfFlux u z/4 := by linear_combination -he/4
  rw [hx,prop5a_cleared_trace]
  dsimp [halfUVelocity,halfZVelocity,r]
  field_simp [hu,hz]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem half_orbit_acceleration (x : ℝ) (Γ : CompleteLevelOrbit halfFlux x)
    (t : ℂ) (hu : Γ.u t ≠ 0) (hz : Γ.z t ≠ 0)
    (hau : AnalyticAt ℂ Γ.u t) (haz : AnalyticAt ℂ Γ.z t) :
    deriv (deriv Γ.u) t = 2*(1+(x:ℂ))*Γ.u t^3+(2-(x:ℂ)^2)*Γ.u t := by
  have hΓ := Γ.equation t hu hz hau haz
  rw [half_velocity _ _ hu hz] at hΓ
  have hdU := hΓ.2.1
  have hdZ := hΓ.2.2
  have hdu : deriv Γ.u =ᶠ[𝓝 t] (fun v => halfUVelocity (Γ.u v) (Γ.z v)) := by
    filter_upwards [hau.eventually_analyticAt,haz.eventually_analyticAt,
      hau.continuousAt.eventually_ne hu,haz.continuousAt.eventually_ne hz] with v hvu hvz hnu hnz
    have hv := (Γ.equation v hnu hnz hvu hvz).2.1
    simpa only [half_velocity _ _ hnu hnz] using hv.deriv
  have hdiu := hdU.inv hu
  have hdiz := hdZ.inv hz
  have hd := (((hdU.mul ((hdU.add hdiu).pow 2)).mul
    ((hdZ.pow 2).sub (hdiz.pow 2))).const_mul (Complex.I/4))
  rw [hdu.deriv_eq]
  have hd' : HasDerivAt (fun v => halfUVelocity (Γ.u v) (Γ.z v))
      (Complex.I/4 *
      ((halfUVelocity (Γ.u t) (Γ.z t)*(Γ.u t+(Γ.u t)⁻¹)^2 +
        Γ.u t*(2*(Γ.u t+(Γ.u t)⁻¹)*(1-(Γ.u t)⁻¹^2)*halfUVelocity (Γ.u t) (Γ.z t))) *
          (Γ.z t^2-(Γ.z t)⁻¹^2) +
        Γ.u t*(Γ.u t+(Γ.u t)⁻¹)^2*((2*Γ.z t+2*(Γ.z t)⁻¹^3)*halfZVelocity (Γ.u t) (Γ.z t)))) t := by
    convert! hd using 1
    · funext v; dsimp [halfUVelocity]; ring
    · simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.inv_apply,
        Prod.fst,Prod.snd,Nat.cast_ofNat,Nat.reduceSub,pow_one]
      field_simp [hu,hz]
      ring_nf
  rw [hd'.deriv]
  exact half_acceleration_algebra _ _ _ hu hz hΓ.1

theorem half_orbit_scalar_equations (x : ℝ) (hx : |x| < 1)
    (Γ : CompleteLevelOrbit halfFlux x)
    (hu0 : Γ.u 0 ≠ 0) (hz0 : Γ.z 0 ≠ 0)
    (hau0 : AnalyticAt ℂ Γ.u 0) (haz0 : AnalyticAt ℂ Γ.z 0) :
    let c : ℂ → ℂ := fun t => (Real.sqrt (1+x):ℂ)*Γ.u t
    (∀ t, AnalyticAt ℂ c t → deriv c t^2 = (1+c t^2)*(1+c t^2-(x:ℂ)^2)) ∧
    (∀ t, AnalyticAt ℂ c t → deriv (deriv c) t = 2*c t^3+((2-x^2:ℝ):ℂ)*c t) := by
  let s : ℂ := Real.sqrt (1+x)
  let c : ℂ → ℂ := fun t => s*Γ.u t
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hx).1])).ne'
  have hs2 : s^2=1+(x:ℂ) := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1+x by linarith [(abs_lt.mp hx).1])
  have hc : MeromorphicOn c univ := by
    intro t ht
    exact analyticAt_const.meromorphicAt.mul (Γ.u_meromorphic.meromorphicOn t ht)
  have hd (t : ℂ) : deriv c t = s*deriv Γ.u t := by
    exact deriv_const_mul_field s
  have hdd (t : ℂ) : deriv (deriv c) t = s*deriv (deriv Γ.u) t := by
    rw [show deriv c = fun t => s*deriv Γ.u t from funext hd]
    exact deriv_const_mul_field s
  have hnear : ∀ᶠ t in 𝓝 (0:ℂ), Γ.u t ≠ 0 ∧ Γ.z t ≠ 0 ∧
      AnalyticAt ℂ Γ.u t ∧ AnalyticAt ℂ Γ.z t := by
    filter_upwards [hau0.continuousAt.eventually_ne hu0,haz0.continuousAt.eventually_ne hz0,
      hau0.eventually_analyticAt,haz0.eventually_analyticAt] with t hu hz hau haz
    exact ⟨hu,hz,hau,haz⟩
  have he : (fun t => deriv c t^2) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun t => (1+c t^2)*(1+c t^2-(x:ℂ)^2)) := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with t ht
    have hΓ := Γ.equation t ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    rw [half_velocity _ _ ht.1 ht.2.1] at hΓ
    have hE := half_energy_algebra _ _ (x:ℂ) ht.1 ht.2.1 hΓ.1
    rw [hd,hΓ.2.1.deriv,mul_pow,hE]
    dsimp [c]
    simp only [mul_pow,hs2]
    ring
  have he2 : deriv (deriv c) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun t => 2*c t^3+((2-x^2:ℝ):ℂ)*c t) := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with t ht
    rw [hdd,half_orbit_acceleration x Γ t ht.1 ht.2.1 ht.2.2.1 ht.2.2.2]
    dsimp [c]
    push_cast
    linear_combination -2*s*Γ.u t^3*hs2
  have hR : MeromorphicOn (fun t => (1+c t^2)*(1+c t^2-(x:ℂ)^2)) univ := by
    intro t ht; have h := hc t ht; fun_prop
  have hR2 : MeromorphicOn (fun t => 2*c t^3+((2-x^2:ℝ):ℂ)*c t) univ := by
    intro t ht; have h := hc t ht; fun_prop
  constructor
  · intro t ht
    exact ExampleProofs.regular_identity _ _ t
      (ProveWalk.meromorphic_germ_global _ _ (hc.deriv.pow 2) hR he t)
      (ht.deriv.pow 2) ((analyticAt_const.add (ht.pow 2)).mul
        ((analyticAt_const.add (ht.pow 2)).sub analyticAt_const))
  · intro t ht
    exact ExampleProofs.regular_identity _ _ t
      (ProveWalk.meromorphic_germ_global _ _ hc.deriv.deriv hR2 he2 t)
      ht.deriv.deriv ((analyticAt_const.mul (ht.pow 3)).add (analyticAt_const.mul ht))

end HarperSquare.PoissonSteps
