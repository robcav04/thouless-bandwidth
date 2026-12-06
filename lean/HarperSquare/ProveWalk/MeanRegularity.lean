import HarperSquare.ProveSite.CutCalibration
import HarperSquare.ProveWalk.PeriodCalibration
import HarperSquare.FoldProofs.ReferenceContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-! Proposition 6.5, Step 3: continuity of both periods, extension of the
generic integer-period condition, and the zero-level calibration.
This module has no dependency on PreprintCircuit or Interfaces. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open MeasureTheory Set
namespace HarperSquare.ProveWalk

lemma scan_period_continuous (f : Flux) :
    Continuous (fun x : band => ∫ k in (0:ℝ)..2*Real.pi, R f k (4*x.val)) := by
  have hscan : Continuous (fun p : band × ℝ => R f p.2 (4*p.1.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have ht : |4*p.1.val| < 4 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      nlinarith [abs_lt.mpr p.1.property]
    have hm : ContinuousAt (fun p : band × ℝ => (p.2,4*p.1.val)) p := by fun_prop
    exact ContinuousAt.comp
      (f := fun p : band × ℝ => (p.2,4*p.1.val))
      (g := fun kt : ℝ × ℝ => R f kt.1 kt.2) (x := p)
      (prop7_density_analytic f p.2 (4*p.1.val) ht).continuousAt hm
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hscan _ _

lemma square_period_continuous : Continuous (fun x : band => 4*K x.val) := by
  have hM : Continuous (fun x : band => M x.val) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (FoldProofs.reference_continuousAt x.val x.property).comp continuous_subtype_val.continuousAt)
  have he : (fun x : band => 4*K x.val) = (fun x => (2*Real.pi)*M x.val) := by
    funext x
    unfold M
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [he]
  exact continuous_const.mul hM

/-- The last paragraph of Proposition 6.5, with its geometric input
isolated as the generic integer-period condition from Steps 1--3. -/
lemma momentum_period_of_generic_quantization (f : Flux) (U : Set band) (hU : Dense U)
    (hper : ∀ x ∈ U, ∃ n : ℤ,
      (2*f.q : ℝ)*(∫ k in (0:ℝ)..2*Real.pi, R f k (4*x.val)) =
        (n:ℝ)*(4*K x.val)) :
    ∀ x : ℝ, x ∈ band → (∫ k in (0:ℝ)..2*Real.pi, R f k (4*x)) = 4*K x := by
  letI : PreconnectedSpace band := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  have hc : (2*f.q : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hq)
  have hP0 : ∀ x : band, 4*K x.val ≠ 0 := by
    intro x hx
    have hpos := reference_positive x.val x.property
    have hz : K x.val = 0 := by linarith
    rw [M,hz,mul_zero] at hpos
    exact lt_irrefl _ hpos
  let x₀ : band := ⟨0,by constructor <;> norm_num⟩
  have hzero : (∫ k in (0:ℝ)..2*Real.pi, R f k (4*x₀.val)) = 4*K x₀.val := by
    -- Proposition 6.5 uses Proposition 5.3's forward-link calibration
    -- (including its continuity extension at the stopped momenta).
    simp [x₀,ProveSite.calibrated_zero_scan,K,delta]
    <;> ring
  have hcal := calibrate_periods (2*f.q : ℝ) hc
    (fun x : band => ∫ k in (0:ℝ)..2*Real.pi, R f k (4*x.val))
    (fun x : band => 4*K x.val) (scan_period_continuous f) square_period_continuous
    hP0 U hU hper x₀ hzero
  intro x hx
  exact hcal ⟨x,hx⟩

end HarperSquare.ProveWalk
