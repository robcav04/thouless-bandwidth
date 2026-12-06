import HarperSquare.FoldProofs.ScanBalance
import HarperSquare.FoldProofs.LogHarmonics
import HarperSquare.FoldProofs.KernelHeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import HarperSquare.FoldProofs.ReciprocalTest
import Mathlib.MeasureTheory.Integral.Prod
import HarperSquare.FoldProofs.PolynomialL1
import Mathlib.MeasureTheory.Measure.OpenPos
import HarperSquare.Layers
import HarperSquare.FoldProofs.MomentKernelMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import HarperSquare.FoldProofs.ScanCore

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

def momentumMeasure : Measure ℝ :=
  (ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc (0:ℝ) (2*Real.pi))

instance momentumMeasure_finite : IsFiniteMeasure momentumMeasure := by
  unfold momentumMeasure
  exact (volume.restrict (Ioc (0:ℝ) (2*Real.pi))).smul_finite
    (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))))

theorem momentum_running_ae : ∀ᵐ k ∂momentumMeasure, Real.sin k ≠ 0 := by
  have hf := analytic_finite_zeros Real.sin (fun x _ => Real.analyticAt_sin)
    ⟨Real.pi/2,by simp⟩ (Icc 0 (2*Real.pi)) isCompact_Icc
  have hm : MeasurableSet {k : ℝ | Real.sin k=0} := isClosed_eq Real.continuous_sin continuous_const |>.measurableSet
  have hzero : (volume.restrict (Ioc (0:ℝ) (2*Real.pi))) {k : ℝ | Real.sin k=0}=0 := by
    rw [Measure.restrict_apply hm]
    apply measure_mono_null _ (hf.measure_zero volume)
    intro k hk
    exact ⟨⟨hk.2.1.le,hk.2.2⟩,hk.1⟩
  apply Measure.ae_smul_measure
  simpa only [ae_iff,not_not] using hzero

theorem B_zero_mean (f : Flux) (x : ℝ) :
    (B f 0 (4*x)).re=∫ k, R f k (4*x) ∂momentumMeasure := by
  have hB : B f 0 (4*x)=((2*Real.pi:ℝ)⁻¹ * (∫ k in (0:ℝ)..2*Real.pi, R f k (4*x)) : ℝ) := by
    simp only [B,Int.cast_zero,neg_zero,zero_mul,phase,Complex.ofReal_zero,Complex.exp_zero,one_mul,
      intervalIntegral.integral_ofReal,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  rw [hB,Complex.ofReal_re,momentumMeasure,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]

end HarperSquare.FoldProofs
