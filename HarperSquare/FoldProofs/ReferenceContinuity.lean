import HarperSquare.FoldProofs.ReferenceProfile
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem reference_continuousAt (x0 : ℝ) (hx0 : x0 ∈ band) : ContinuousAt M x0 := by
  let r := (|x0|+1)/2
  have hr : 0 < r ∧ r < 1 ∧ |x0| < r := by
    refine ⟨?_,?_,?_⟩ <;> dsimp [r] <;> nlinarith [abs_nonneg x0,abs_lt.mpr hx0]
  have hr2 : 0 < 1-r^2 := by nlinarith
  let ν := volume.restrict (Ioc (0:ℝ) (Real.pi/2))
  have hs (x ψ : ℝ) (hx : x ∈ Icc (-r) r) : 1-r^2 ≤ 1-x^2*Real.sin ψ^2 := by
    have hxa : |x| ≤ r := abs_le.mpr hx
    have hx2 : x^2 ≤ r^2 := by nlinarith [sq_abs x,abs_nonneg x]
    have hsin : Real.sin ψ^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ,sq_nonneg (Real.cos ψ)]
    nlinarith [mul_le_mul_of_nonneg_left hsin (sq_nonneg x)]
  have hc : ContinuousOn (fun x => ∫ ψ, (delta x ψ)⁻¹ ∂ν) (Icc (-r) r) := by
    apply continuousOn_of_dominated (bound := fun _ => (Real.sqrt (1-r^2))⁻¹)
    · intro x _
      exact (by unfold delta; fun_prop : Measurable (fun ψ => (delta x ψ)⁻¹)).aestronglyMeasurable
    · intro x hx
      apply Eventually.of_forall
      intro ψ
      unfold delta
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact (inv_le_inv₀ (Real.sqrt_pos.mpr (hr2.trans_le (hs x ψ hx)))
        (Real.sqrt_pos.mpr hr2)).mpr (Real.sqrt_le_sqrt (hs x ψ hx))
    · exact integrable_const _
    · apply Eventually.of_forall
      intro ψ
      unfold delta
      apply ContinuousOn.inv₀ (by fun_prop)
      intro x hx
      exact (Real.sqrt_pos.mpr (hr2.trans_le (hs x ψ hx))).ne'
  have hxmem : x0 ∈ Icc (-r) r := ⟨by linarith [neg_abs_le x0],by linarith [le_abs_self x0]⟩
  have hxn : Icc (-r) r ∈ 𝓝 x0 := Icc_mem_nhds (by linarith [neg_abs_le x0]) (by linarith [le_abs_self x0])
  have ha := (hc x0 hxmem).continuousAt hxn
  have he : M=(fun x => (2/Real.pi)*(∫ ψ, (delta x ψ)⁻¹ ∂ν)) := by
    funext x
    rw [M,K,intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ Real.pi/2)]
  rw [he]
  exact continuousAt_const.mul ha

theorem reference_at_zero : M 0=1 := by
  simp only [M,K,delta,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,sub_zero,Real.sqrt_one,inv_one,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  field_simp

end HarperSquare.FoldProofs
