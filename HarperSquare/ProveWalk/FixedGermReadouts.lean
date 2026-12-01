import HarperSquare.ProveWalk.PhysicalBoundaryFourier
import HarperSquare.ProveWalk.ReflectionStoppedHeights
import HarperSquare.ProveWalk.EvenOrbitReadoutSign
import HarperSquare.ProveWalk.OrbitPhysicalPeriods

/-! Proposition 7.3 Steps 2--3 for every supplied regular
fixed germ, including one-channel germs. All orbit and readout properties
are assembled here; Step 1's sign-selected existence witness remains
separate, as in the printed proof. -/
set_option autoImplicit false
noncomputable section
open scoped Topology ComplexConjugate
open Set Filter
namespace HarperSquare.ProveWalk

structure ReflectionOrbitReadouts {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x) : Prop where
  positive : 0 < 4*K x
  analytic : ∀ v : ℝ, AnalyticAt ℂ Γ.w v
  continuous : Continuous (fun v : ℝ => Γ.w v)
  periodic : Function.Periodic (fun v : ℝ => Γ.w v) (4*K x)
  disk : ∀ v : ℝ, ‖Γ.w v‖ < 1
  varies : ∃ a ∈ Icc 0 (4*K x), ∃ b ∈ Icc 0 (4*K x), Γ.w a ≠ Γ.w b
  odd_imaginary : Odd f.q → ∀ v : ℝ, (Γ.w v).re = 0
  even_real : Even f.q → ∀ v : ℝ, (Γ.w v).im = 0
  sign_readout : Even f.q → ∀ v : ℝ, realSign (Γ.w v).re = realSign (g f x-g f (-x))
  mean_time : (4*K x)/(2*Real.pi) = M x
  height : (2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..(4*K x), (1+Γ.w v)/(1-Γ.w v)) = (g f x:ℂ)
  reciprocal_height : (2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..(4*K x), (1-Γ.w v)/(1+Γ.w v)) = (g f (-x):ℂ)
  layers : ∀ ℓ : ℤ, B f ℓ (4*x) = (2*Real.pi:ℂ)⁻¹*∫ v in (0:ℝ)..(4*K x), Γ.w v^ℓ.natAbs
  poisson : ∀ k : ℝ, R f k (4*x) = (2*Real.pi)⁻¹*
    ∫ v in (0:ℝ)..(4*K x), (1-‖Γ.w v‖^2)/‖phase (-k)-Γ.w v‖^2
  orbit_period : Preprint.OrbitPeriod Γ (4*K x)
  least_period : ∀ s : ℝ, 0 < s → Preprint.OrbitPeriod Γ s → 4*K x ≤ s
  simple : ∀ a b : ℝ,
    ((fun t : ℂ => (Γ.u (t+a),Γ.z (t+a))) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun t => (Γ.u (t+b),Γ.z (t+b)))) → ∃ n : ℤ, a-b = (n:ℝ)*(4*K x)
  fixed : ∀ᶠ t in 𝓝[≠] (0:ℂ), (Γ.u (conj t),Γ.z (conj t)) =
    Preprint.complexReflection f (Γ.u t,Γ.z t)

lemma complete_fixed_readouts {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : 0 < |x| ∧ |x| < 1) (germ : Preprint.LevelGerm f x) (hg : Preprint.FixedGerm germ)
    (Γ : Preprint.CompleteLevelOrbit f x)
    (hΓu : Γ.u =ᶠ[𝓝[≠] (0:ℂ)] germ.u) (hΓz : Γ.z =ᶠ[𝓝[≠] (0:ℂ)] germ.z) :
    ReflectionOrbitReadouts Γ := by
  have hstart := complete_fixed_initial germ hg Γ hΓu hΓz
  have hwa0 := hstart.2.2.2.1
  have hd0 := hstart.2.2.2.2.1
  have hfixed := hstart.2.2.2.2.2
  have hhit := fixed_complete_meets_unit_circle germ hg Γ hΓu hΓz
  have hpos := square_period_pos x hx.2
  have hper := orbit_physical_positive_period C Γ hx.2 hhit
  have hreal := orbit_real_disk C Γ hx.2 hwa0 hd0
  have hcont : Continuous (fun v : ℝ => Γ.w v) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (hreal v).1.continuousAt.comp Complex.continuous_ofReal.continuousAt
  obtain ⟨h,hp,hupper,hlower,hstrip⟩ := fixed_physical_strip C Γ hx.2 hwa0 hd0 hfixed hhit
  have hlayers := reflection_strip_layers C Γ hx.2 h hp hper hupper hstrip
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith [hx.2]
  have hpoisson := poisson_from_layers f (4*x) ht (fun v : ℝ => Γ.w v) (4*K x) hpos.le
    hcont (fun v => (hreal v).2) hlayers
  have hheights := reflection_stopped_heights f x hx.2 (fun v : ℝ => Γ.w v) (4*K x) hpos.le
    hcont (fun v => (hreal v).2) hlayers
  have haxes := fixed_multiplier_axes Γ hfixed
  refine {
    positive := hpos
    analytic := fun v => (hreal v).1
    continuous := hcont
    periodic := ?_
    disk := fun v => (hreal v).2
    varies := orbit_varies_on_period Γ _ hpos (fun v => (hreal v).1)
    odd_imaginary := haxes.1
    even_real := haxes.2
    sign_readout := ?_
    mean_time := ?_
    height := hheights.1
    reciprocal_height := hheights.2
    layers := hlayers
    poisson := hpoisson
    orbit_period := hper
    least_period := fun s hs hsp => orbit_physical_least_period C Γ hx.2 hhit s hs hsp
    simple := fun a b he => orbit_physical_simple C Γ hx.2 hhit a b he
    fixed := hfixed }
  · intro v
    simpa only [Complex.ofReal_add] using orbit_period_multiplier Γ (4*K x) hper (v:ℂ)
  · intro hq
    exact even_fixed_readout_sign Γ hq hx.1 (4*K x) hpos hcont (fun v => (hreal v).1)
      (fun v => (hreal v).2) hfixed hheights
  · unfold M
    field_simp [Real.pi_ne_zero]
    <;> ring

lemma fixed_germ_has_readouts (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (C : PhysicalCircuitData f x) (germ : Preprint.LevelGerm f x) (hg : Preprint.FixedGerm germ) :
    ∃ Γ : Preprint.CompleteLevelOrbit f x,
      Γ.u =ᶠ[𝓝[≠] (0:ℂ)] germ.u ∧ Γ.z =ᶠ[𝓝[≠] (0:ℂ)] germ.z ∧ ReflectionOrbitReadouts Γ := by
  obtain ⟨Γ,hΓu,hΓz⟩ := Preprint.complete_level_flow f x hx germ
  exact ⟨Γ,hΓu,hΓz,complete_fixed_readouts C hx germ hg Γ hΓu hΓz⟩

end HarperSquare.ProveWalk
