import HarperSquare.FoldProofs.ScanCore
import HarperSquare.FoldProofs.CompactRegularity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
open scoped Topology
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.FoldProofs

theorem unit_phase_arg (z : ℂ) (hz : ‖z‖=1) : phase z.arg=z := by
  simpa only [hz,Complex.ofReal_one,one_mul,phase] using Complex.norm_mul_exp_arg_mul_I z

theorem phase_injOn_centered : InjOn phase (Ioc (-Real.pi) Real.pi) := by
  intro x hx y hy hxy
  apply Circle.exp_injOn_Ioc (by linarith : Real.pi-(-Real.pi) ≤ 2*Real.pi) hx hy
  exact Subtype.ext hxy

theorem scanLevel_periodic (f : Flux) (k : ℝ) : Function.Periodic (scanLevel f k) (2*Real.pi) := by
  intro θ
  unfold scanLevel
  rw [phase_periodic]

theorem scanLevel_endpoints (f : Flux) (k : ℝ) : scanLevel f k (-Real.pi)=scanLevel f k Real.pi := by
  have hh := scanLevel_periodic f k (-Real.pi)
  rw [show -Real.pi+2*Real.pi=Real.pi by ring] at hh
  exact hh.symm

theorem trace_phase_scanLevel (f : Flux) (k θ : ℝ) :
    D f (rapidity k) (phase θ)=((4*scanLevel f k θ:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.ofReal_re,scanLevel]
    ring
  · simpa only [Complex.ofReal_im] using prop6a_trace_real f (rapidity k) (phase θ) (phase_norm θ)

theorem scanLevel_eq_iff (f : Flux) (k θ s : ℝ) :
    scanLevel f k θ=s ↔ D f (rapidity k) (phase θ)=4*s := by
  rw [trace_phase_scanLevel]
  constructor
  · intro h
    exact_mod_cast congrArg (fun t : ℝ => 4*t) h
  · intro h
    have hh : (4:ℝ)*scanLevel f k θ=4*s := by exact_mod_cast h
    linarith

theorem phase_fibre_equiv (f : Flux) (k s : ℝ) (hs : s ≠ scanLevel f k Real.pi) :
    ∃ e : intervalFibre (scanLevel f k) (-Real.pi) Real.pi s ≃ phaseRoots f k s,
      ∀ θ, (e θ).val=phase θ.val := by
  classical
  let φ : intervalFibre (scanLevel f k) (-Real.pi) Real.pi s → phaseRoots f k s :=
    fun θ => ⟨phase θ.val,phase_norm _,(scanLevel_eq_iff f k θ.val s).mp θ.property.2⟩
  have hioc (θ : intervalFibre (scanLevel f k) (-Real.pi) Real.pi s) : θ.val ∈ Ioc (-Real.pi) Real.pi := by
    have hne : θ.val ≠ -Real.pi := by
      intro hzero
      apply hs
      rw [← θ.property.2,hzero,scanLevel_endpoints]
    exact ⟨lt_of_le_of_ne θ.property.1.1 hne.symm,θ.property.1.2⟩
  have hb : Function.Bijective φ := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact phase_injOn_centered (hioc x) (hioc y) (congrArg Subtype.val hxy)
    · intro z
      have he := unit_phase_arg z.val z.property.1
      have hF : scanLevel f k z.val.arg=s := (scanLevel_eq_iff f k z.val.arg s).mpr (by rw [he]; exact z.property.2)
      refine ⟨⟨z.val.arg,⟨⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩,hF⟩⟩,?_⟩
      exact Subtype.ext he
  exact ⟨Equiv.ofBijective φ hb,fun _ => rfl⟩

theorem scanLevel_inverse_deriv (f : Flux) (k θ : ℝ) :
    |(deriv (scanLevel f k) θ)⁻¹|=4*‖(Dtheta f (rapidity k) (phase θ))⁻¹‖ := by
  have hd : Dtheta f (rapidity k) (phase θ)=((Dtheta f (rapidity k) (phase θ)).re:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using trace_theta_real f (rapidity k) (phase θ) (phase_norm θ)
  rw [scanLevel_deriv,hd]
  simp only [Complex.ofReal_re,inv_div,abs_div,norm_inv,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  ring

theorem scan_map_centered (f : Flux) (k : ℝ) :
    Measure.map (scanLevel f k) (volume.restrict (Ioc (0:ℝ) (2*Real.pi)))=
      Measure.map (scanLevel f k) (volume.restrict (Icc (-Real.pi) Real.pi)) := by
  have hc : Continuous (scanLevel f k) := continuous_iff_continuousAt.mpr fun θ => (scanLevel_analytic f k θ).continuousAt
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro c
  change (∫ x, c.toContinuousMap x ∂Measure.map (scanLevel f k) (volume.restrict (Ioc 0 (2*Real.pi)))) =
    (∫ x, c.toContinuousMap x ∂Measure.map (scanLevel f k) (volume.restrict (Icc (-Real.pi) Real.pi)))
  rw [integral_map hc.measurable.aemeasurable c.continuous.aestronglyMeasurable,
    integral_map hc.measurable.aemeasurable c.continuous.aestronglyMeasurable,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi),
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hp : Function.Periodic (fun θ => c.toContinuousMap (scanLevel f k θ)) (2*Real.pi) := by
    intro θ
    dsimp only
    rw [scanLevel_periodic f k]
  have hh := hp.intervalIntegral_add_eq (-Real.pi) 0
  simpa only [zero_add,show -Real.pi+2*Real.pi=Real.pi by ring] using hh.symm

end HarperSquare.FoldProofs
