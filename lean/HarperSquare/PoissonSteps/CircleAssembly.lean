import HarperSquare.PoissonSteps.HalfStrip
import HarperSquare.PoissonSteps.CircleClock
import HarperSquare.ProveWalk.EvenFixedOrbit

/-! Example 7.4: assemble the already computed explicit circle and area
coefficient with the complete orbit, by ordinary flow uniqueness. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HarperSquare.PoissonSteps
open Preprint ProveWalk

theorem HalfTurningOrbit.real_regular {x : ℝ} (O : HalfTurningOrbit x) (hx : |x| < 1) :
    ∀ v : ℝ, O.orbit.u v≠0 ∧ O.orbit.z v≠0 ∧
      AnalyticAt ℂ O.orbit.u v ∧ AnalyticAt ℂ O.orbit.z v := by
  have hs : (Real.sqrt (1+x):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hx).1])).ne'
  have hc := O.scalar_data hx
  have hline := reflection_scalar_line x (abs_lt.mp hx) O.c
    (fun t => ProveFlow.nf_regular_or_pole O.c hc.1 t) hc.2.2.2.2.2
    hc.2.1 hc.2.2.1 hc.2.2.2.1
  have he : O.orbit.u = fun t => O.c t/(Real.sqrt (1+x):ℂ) := by
    funext t
    dsimp [HalfTurningOrbit.c]
    field_simp [hs]
  intro v
  have hd := ExampleProofs.delta_positive x hx (oneSiteAngle x v)
  have hcu : O.c v≠0 := by
    rw [(hline v).2]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne')
  have hu : O.orbit.u v≠0 := by rw [he]; exact div_ne_zero hcu hs
  have hua : AnalyticAt ℂ O.orbit.u v := by
    rw [he]
    exact (hline v).1.div analyticAt_const hs
  have hzunit := even_fixed_z_unit O.orbit (show Even halfFlux.q by decide) (O.fixed_germ hx) v
  have hz : O.orbit.z v≠0 := by intro he; rw [he,norm_zero] at hzunit; norm_num at hzunit
  exact ⟨hu,hz,hua,meromorphic_nf_analytic_of_ne_zero O.orbit.z v (O.orbit.z_meromorphic (mem_univ _)) hz⟩

theorem circle_curve_velocity (A : ℝ → ℝ → ℝ) (Z : ℝ → ℝ → ℂ)
    (x : ℝ) (hx : x∈band)
    (hA : ∀ t∈band, ∀ a, 0<A t a)
    (hAx : ∀ a, DifferentiableAt ℝ (fun t => A t a) x)
    (hAa : ∀ a, DifferentiableAt ℝ (A x) a)
    (hZx : ∀ a, DifferentiableAt ℝ (fun t => Z t a) x)
    (hZa : ∀ a, DifferentiableAt ℝ (Z x) a)
    (hunit : ∀ t∈band, ∀ a, ‖Z t a‖=1)
    (hlevel : ∀ t∈band, ∀ a, D halfFlux (Complex.I*A t a) (Z t a)=(4*t:ℂ))
    (σ : ℝ → ℝ)
    (hσ : ∀ a, -2*(deriv (fun t => Real.log (A t a)) x *
      (deriv (Z x) a/(Complex.I*Z x a)).re -
      deriv (fun t => Real.log (A x t)) a *
      (deriv (fun t => Z t a) x/(Complex.I*Z x a)).re)=σ a) :
    ∀ a, HasDerivAt (fun b => (Complex.I*(A x b:ℂ),Z x b))
      ((σ a:ℂ) • flowVelocity halfFlux (Complex.I*A x a,Z x a)) a := by
  intro a
  let Q : ℝ → ℝ → TimePair := fun t b => (Complex.I*(A t b:ℂ),Z t b)
  let X : TimePair := (deriv (fun t => Complex.I*(A t a:ℂ)) x,deriv (fun t => Z t a) x)
  let Y : TimePair := (deriv (fun b => Complex.I*(A x b:ℂ)) a,deriv (Z x) a)
  have hp : (Q x a).1≠0 ∧ (Q x a).2≠0 :=
    ⟨mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hA x hx a).ne'),
      by intro he; change Z x a=0 at he; have hh:=hunit x hx a; rw [he,norm_zero] at hh; norm_num at hh⟩
  have hDX : HasDerivAt (fun t => Q t a) X x :=
    (((hAx a).hasDerivAt.ofReal_comp.const_mul Complex.I).differentiableAt.hasDerivAt).prodMk (hZx a).hasDerivAt
  have hDY : HasDerivAt (Q x) Y a :=
    (((hAa a).hasDerivAt.ofReal_comp.const_mul Complex.I).differentiableAt.hasDerivAt).prodMk (hZa a).hasDerivAt
  have heX : (fun t => D halfFlux (Q t a).1 (Q t a).2)=ᶠ[𝓝 x] (fun t => (4*t:ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact hlevel t ht a
  have hlevX : HasDerivAt (fun t => D halfFlux (Q t a).1 (Q t a).2) (4*1) x := by
    exact ((hasDerivAt_id x).ofReal_comp.const_mul (4:ℂ)).congr_of_eventuallyEq heX
  have hlevY : HasDerivAt (fun b => D halfFlux (Q x b).1 (Q x b).2) (4*0) a := by
    have he : (fun b => D halfFlux (Q x b).1 (Q x b).2)=fun _ => (4*x:ℂ) :=
      funext fun b => hlevel x hx b
    rw [he]
    simpa using hasDerivAt_const a (4*x:ℂ)
  have hX := real_level_derivative halfFlux _ x hp X hDX 1 hlevX
  have hY := real_level_derivative halfFlux _ a hp Y hDY 0 hlevY
  have hcoef : elapsedArea halfFlux (Q x a) X Y=(σ a:ℂ) := by
    rw [circle_area_coefficient A Z x a (hA x hx a) (hAx a) (hAa a) (hZx a) (hZa a)
      (by filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht; exact hunit t ht a)
      (Eventually.of_forall (hunit x hx)),hσ a]
  have hvel := area_determines_velocity halfFlux (Q x a) X Y hp hX hY
  rw [hcoef] at hvel
  rw [hvel] at hDY
  exact hDY

theorem explicit_circle_orbit (A : ℝ → ℝ → ℝ) (Z : ℝ → ℝ → ℂ)
    (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (hA : ∀ t∈band, ∀ a, 0<A t a)
    (hAx : ∀ a, DifferentiableAt ℝ (fun t => A t a) x)
    (hAa : ∀ a, DifferentiableAt ℝ (A x) a)
    (hZx : ∀ a, DifferentiableAt ℝ (fun t => Z t a) x)
    (hZa : ∀ a, DifferentiableAt ℝ (Z x) a)
    (hunit : ∀ t∈band, ∀ a, ‖Z t a‖=1)
    (hlevel : ∀ t∈band, ∀ a, D halfFlux (Complex.I*A t a) (Z t a)=(4*t:ℂ))
    (σ : ℝ → ℝ) (hσc : Continuous σ)
    (hσ : ∀ a, -2*(deriv (fun t => Real.log (A t a)) x *
      (deriv (Z x) a/(Complex.I*Z x a)).re -
      deriv (fun t => Real.log (A x t)) a *
      (deriv (fun t => Z t a) x/(Complex.I*Z x a)).re)=σ a)
    (hA0 : A x 0=(Real.sqrt (1+x))⁻¹) (hZ0 : Z x 0=Complex.I) :
    ∃ O : HalfTurningOrbit x, ∀ a : ℝ,
      (O.orbit.u ((∫ b in (0:ℝ)..a, σ b : ℝ):ℂ),O.orbit.z ((∫ b in (0:ℝ)..a, σ b : ℝ):ℂ))=
        (Complex.I*A x a,Z x a) := by
  obtain ⟨O⟩ := exists_half_turning_orbit x hx
  let T : ℝ → ℝ := fun a => ∫ b in (0:ℝ)..a, σ b
  have hT : ∀ a, HasDerivAt T (σ a) a := fun a =>
    intervalIntegral.integral_hasDerivAt_right (hσc.intervalIntegrable 0 a) hσc.stronglyMeasurable.stronglyMeasurableAtFilter hσc.continuousAt
  have hQ := circle_curve_velocity A Z x (abs_lt.mp hx.2) hA hAx hAa hZx hZa hunit hlevel σ hσ
  have hreg0 := O.real_regular hx.2 0
  have hlevel0 := (O.orbit.equation 0 hreg0.1 hreg0.2.1 hreg0.2.2.1 hreg0.2.2.2).1
  rw [O.u0] at hlevel0
  -- The continued quartic gives z=±i. The chosen normalization is the
  -- matching k′=0 point; k′=2π is the other sign on the same circle.
  have hselected : O.orbit.z 0=Z x 0 := by
    rcases half_turning_roots x hx (O.orbit.z 0) hreg0.2.1 hlevel0 with hplus|hminus
    · rw [hplus,hZ0]
    · have him := congrArg Complex.im (O.z0.symm.trans hminus)
      norm_num at him
  have hinit : (O.orbit.u (T 0),O.orbit.z (T 0))=(Complex.I*A x 0,Z x 0) := by
    simp only [T,intervalIntegral.integral_same,Complex.ofReal_zero,O.u0,hselected,hA0]
    rw [div_eq_mul_inv,Complex.ofReal_inv]
  exact ⟨O,orbit_reparametrization halfFlux x O.orbit (O.real_regular hx.2)
    T σ hT hσc _ hQ hinit⟩

end HarperSquare.PoissonSteps
