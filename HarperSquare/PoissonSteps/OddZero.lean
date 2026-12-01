import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Analysis.Complex.Basic

/-! Section 7 parity paragraph and Proposition 7.3: a continuous
imaginary orbit with zero first moment crosses zero during a period.
The integral mean-value theorem is the elementary continuity deduction. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace HarperSquare.PoissonSteps

theorem imaginary_zero_of_mean_zero (w : ℝ → ℂ) (T : ℝ) (hT : 0 < T)
    (hc : Continuous w) (him : ∀ t, (w t).re=0)
    (hm : (∫ t in (0:ℝ)..T, w t)=0) :
    ∃ t ∈ Icc 0 T, w t=0 := by
  have hi : (∫ t in (0:ℝ)..T, (w t).im)=0 := by
    have he := Complex.imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ:=volume) 0 T)
    simpa only [hm,map_zero,Complex.imCLM_apply] using he
  obtain ⟨t,ht,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg
    (a := 0) (b := T) (μ := volume) (f := fun t => (w t).im) (g := fun _ => (1:ℝ))
    (Complex.continuous_im.comp hc).continuousOn
    (intervalIntegrable_const) (fun _ _ => zero_le_one)
  have hz : (w t).im=0 := by
    simp only [mul_one,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,hi] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hT.ne'
  exact ⟨t,by simpa only [uIcc_of_le hT.le] using ht,Complex.ext (him t) hz⟩

end HarperSquare.PoissonSteps
