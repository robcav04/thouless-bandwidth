import HarperSquare.PreprintCircuitTime
import HarperSquare.ProveWalk.ReflectionExistence
import HarperSquare.PoissonSteps.LowerBoundary
import HarperSquare.PoissonSteps.EvenRemainder

/-! The reflection circle (Proposition 7.3). This statement sits after `PreprintCircuitTime`, since its proof uses the
circuits of the physical branches (Proposition 7.1). -/

noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial Asymptotics
namespace HarperSquare

theorem input_rotation_interface : ReflectionMeasurement := by
  -- Proposition 7.3, Step 1: tune the fixed locus to the prescribed level.
  -- Steps 2--3 extend every fixed germ, locate the nearest physical lines,
  -- orient the upper boundary, and deform its Fourier integrals to the circle.
  have hall (f : Flux) (x : ℝ) (hx0 : 0 < |x|) (hx1 : |x| < 1) :
      (∃ germ : Preprint.LevelGerm f x, Preprint.FixedGerm germ) ∧
      ∀ germ : Preprint.LevelGerm f x, Preprint.FixedGerm germ →
        ∃ Γ : RotationCircle f x,
          Γ.orbit.u =ᶠ[𝓝[≠] (0:ℂ)] germ.u ∧ Γ.orbit.z =ᶠ[𝓝[≠] (0:ℂ)] germ.z := by
    obtain ⟨C⟩ := ProveWalk.physical_circuit_data f x hx1
    obtain ⟨hex,hsign⟩ := ProveWalk.reflection_germ_existence_sign f x ⟨hx0,hx1⟩ C
    refine ⟨hex,?_⟩
    intro germ hg
    obtain ⟨Γ,hΓu,hΓz,hR⟩ := ProveWalk.fixed_germ_has_readouts f x ⟨hx0,hx1⟩ C germ hg
    refine ⟨{
      T := 4*K x
      positive_period := hR.positive
      w := fun v : ℝ => Γ.w v
      continuous := hR.continuous
      periodic := hR.periodic
      disk := hR.disk
      varies := hR.varies
      odd_imaginary := hR.odd_imaginary
      even_real := hR.even_real
      even_sign := fun hq v => (hR.sign_readout hq v).trans (hsign hq)
      mean_time := hR.mean_time
      height := hR.height
      reciprocal_height := hR.reciprocal_height
      layers := hR.layers
      orbit := Γ
      orbit_w := fun _ => rfl
      elapsed_period := rfl
      least_period := hR.least_period
      orbit_period := hR.orbit_period
      fixed := hR.fixed
      simple := hR.simple
      poisson := hR.poisson },hΓu,hΓz⟩
  refine ⟨?_,hall⟩
  intro f x hx0 hx1
  obtain ⟨germ,hg⟩ := (hall f x hx0 hx1).1
  obtain ⟨Γ,hΓu,hΓz⟩ := (hall f x hx0 hx1).2 germ hg
  exact ⟨Γ⟩

/-- Proposition 7.3 Step 3: the lower physical boundary has decreasing
momentum, including passage through the resolved stops. Here speed is dτ/dk. -/
theorem lower_physical_boundary_decreasing {f : Flux} {x : ℝ}
    (C : ProveWalk.PhysicalCircuitData f x) (Γ : Preprint.CompleteLevelOrbit f x)
    (hx : |x|<1) (h : ℝ) (hp : 0<h)
    (hlower : ∀ v : ℝ, ‖Γ.w ((v:ℂ)-(h:ℂ)*Complex.I)‖=1)
    (hstrip : ∀ t : ℂ, |t.im|<h → AnalyticAt ℂ Γ.w t ∧ ‖Γ.w t‖<1) :
    ∃ s : ℂ, ∃ a : ℝ, ∃ m : Fin (2*f.q), s.im= -h ∧ Real.sin a≠0 ∧
      AnalyticAt ℂ (ProveWalk.shiftOrbit Γ s).u 0 ∧
      AnalyticAt ℂ (ProveWalk.shiftOrbit Γ s).z 0 ∧
      ((ProveWalk.shiftOrbit Γ s).u 0,(ProveWalk.shiftOrbit Γ s).z 0)=
        ((rapidity a:ℂ),C.z m a) ∧ ∀ k : ℝ, C.speed m k<0 :=
  PoissonSteps.lower_physical_decreasing_match C Γ hx h hp hlower hstrip

/-- Proposition 7.3 Step 1, even tuning: both displayed forms of
the quadratic-order remainder, for each fixed finite nonzero z. -/
theorem even_fixed_tuning_remainder (f : Flux) (hq : Even f.q) (z : ℂ) (hz : z≠0) :
    ((fun A : ℝ => D f (Complex.I*(A:ℂ)) z-
      (Complex.I*(A:ℂ))^f.q*(z+z⁻¹)^f.q) =O[atTop]
        (fun A : ℝ => A^(f.q-2))) ∧
    ((fun A : ℝ => D f (Complex.I*(A:ℂ)) z-
      (chi f:ℂ)*(A:ℂ)^f.q*(z+z⁻¹)^f.q) =O[atTop]
        (fun A : ℝ => A^(f.q-2))) := by
  have hh := PoissonSteps.imaginary_trace_remainder f hq z hz
  refine ⟨hh,?_⟩
  simpa only [mul_pow,(ProveWalk.even_I_power_chi f hq).1] using hh

end HarperSquare
