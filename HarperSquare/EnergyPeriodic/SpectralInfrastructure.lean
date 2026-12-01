import HarperSquare.Foundations.Operator
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Spectrum membership from approximate eigenvectors

Away from the spectrum, the resolvent bounds every vector by its residual under the shifted
operator, so unbounded residual-to-norm ratios, or unbounded test-vector norms against a bounded
residual, or a residual tending to zero along unit vectors, each force a point into the spectrum.
For a self-adjoint operator on a Hilbert space these criteria are also necessary: a self-adjoint
operator bounded below is invertible, so every real spectral point admits unit approximate
eigenvectors with arbitrarily small residual.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology
open scoped NNReal InnerProductSpace

namespace AubryAndre

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Outside the spectrum, the inverse bounds every vector by its residual. -/
theorem norm_le_residual_of_not_mem_spectrum (T : H →L[ℂ] H) (z : ℂ)
    (hz : z ∉ spectrum ℂ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H, ‖u‖ ≤ C * ‖T u - z • u‖ := by
  obtain ⟨U, hU⟩ := spectrum.notMem_iff.mp hz
  let B : H →L[ℂ] H := ↑U⁻¹
  refine ⟨‖B‖ + 1, by positivity, ?_⟩
  intro u
  have hinv : B (z • u - T u) = u := by
    have h := congrArg (fun S : H →L[ℂ] H => S u) U.inv_val
    simpa only [Units.inv_eq_val_inv, ContinuousLinearMap.mul_apply, hU,
      ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.algebraMap_apply, ContinuousLinearMap.one_apply, B] using h
  calc
    ‖u‖ = ‖B (z • u - T u)‖ := congrArg norm hinv.symm
    _ ≤ ‖B‖ * ‖z • u - T u‖ := B.le_opNorm _
    _ = ‖B‖ * ‖T u - z • u‖ := by rw [norm_sub_rev]
    _ ≤ (‖B‖ + 1) * ‖T u - z • u‖ := by
      apply mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

section Hilbert

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A self-adjoint operator which is bounded below is invertible. -/
theorem isUnit_of_selfAdjoint_boundedBelow (T : K →L[ℂ] K) (hT : IsSelfAdjoint T)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ u : K, ‖u‖ ≤ C * ‖T u‖) : IsUnit T := by
  have hanti : AntilipschitzWith ⟨C, hC⟩ T := T.antilipschitz_of_bound hbound
  rw [ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_, ⟨_, hanti⟩⟩
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx
  have hz : T x = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hi := hx (T (T x)) ⟨T x, rfl⟩
    exact (hT.isSymmetric (T x) x).symm.trans hi
  apply hanti.injective
  simpa using hz

/-- Every real spectral point of a self-adjoint operator has arbitrarily
small residual-to-norm ratios. -/
theorem residual_ratios_of_mem_spectrum (T : K →L[ℂ] K) (hT : IsSelfAdjoint T)
    (E : ℝ) (hE : (E : ℂ) ∈ spectrum ℂ T) :
    ∀ C : ℝ, 0 < C → ∃ u : K, C * ‖T u - (E : ℂ) • u‖ < ‖u‖ := by
  intro C hC
  by_contra h
  push_neg at h
  let S : K →L[ℂ] K := algebraMap ℂ (K →L[ℂ] K) (E : ℂ) - T
  have hS : IsSelfAdjoint S := by
    exact (IsSelfAdjoint.algebraMap _ (by simp [isSelfAdjoint_iff])).sub hT
  have hbound : ∀ u : K, ‖u‖ ≤ C * ‖S u‖ := by
    intro u
    simpa only [S, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.algebraMap_apply, norm_sub_rev] using h u
  exact (spectrum.notMem_iff.mpr
    (isUnit_of_selfAdjoint_boundedBelow S hS C hC.le hbound)) hE

/-- Unit approximate eigenvectors exist at every real spectral point of a
self-adjoint operator. -/
theorem exists_unit_approximate_eigenvector (T : K →L[ℂ] K) (hT : IsSelfAdjoint T)
    (E : ℝ) (hE : (E : ℂ) ∈ spectrum ℂ T) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : K, ‖u‖ = 1 ∧ ‖T u - (E : ℂ) • u‖ < ε := by
  obtain ⟨v, hv⟩ := residual_ratios_of_mem_spectrum T hT E hE ε⁻¹ (inv_pos.mpr hε)
  have hvpos : 0 < ‖v‖ := lt_of_le_of_lt (by positivity) hv
  have hvne : ‖v‖ ≠ 0 := ne_of_gt hvpos
  refine ⟨(‖v‖⁻¹ : ℂ) • v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hvne]
  · have hres : T ((‖v‖⁻¹ : ℂ) • v) - (E : ℂ) • ((‖v‖⁻¹ : ℂ) • v) =
        (‖v‖⁻¹ : ℂ) • (T v - (E : ℂ) • v) := by
      rw [map_smul, smul_sub, smul_comm (E : ℂ)]
    rw [hres, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    have hv' : ‖T v - (E : ℂ) • v‖ < ε * ‖v‖ := by
      rw [← div_eq_inv_mul, div_lt_iff₀ hε] at hv
      simpa only [mul_comm] using hv
    rw [← div_eq_inv_mul, div_lt_iff₀ hvpos]
    exact hv'

end Hilbert

end AubryAndre
