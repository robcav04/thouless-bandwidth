import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology unitInterval
open Set Filter MeasureTheory Complex
namespace HarperSquare.ProveEdges

def complexOneForm (F : ℂ → ℂ) (w : ℂ) : ℂ →L[ℂ] ℂ :=
  F w • ContinuousLinearMap.id ℂ ℂ

/-- Holomorphic contour deformation in the upper energy half-plane.
The homotopy may meet regular real boundary points, where only continuity
is needed. This supplies the vanishing contour in 9.2, Step 1. -/
lemma upper_holomorphic_homotopy_balance (F : ℂ → ℂ)
    (hF : ∀ w : ℂ, 0 < w.im → AnalyticAt ℂ F w)
    {a b c d : ℂ} (γ₁ : Path a b) (γ₂ : Path c d)
    (φ : (γ₁ : C(I, ℂ)).Homotopy γ₂)
    (hup : ∀ s ∈ Ioo (0:I) 1, ∀ t ∈ Ioo (0:I) 1, 0 < (φ (s,t)).im)
    (hc : ContinuousOn F (Set.range φ))
    (hsmooth : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ => Set.IccExtend zero_le_one (φ.extend xy.1) xy.2) (Icc 0 1)) :
    (∫ᶜ w in γ₁, complexOneForm F w)+(∫ᶜ w in φ.evalAt 1, complexOneForm F w) =
      (∫ᶜ w in γ₂, complexOneForm F w)+(∫ᶜ w in φ.evalAt 0, complexOneForm F w) := by
  let U : Set ℂ := Set.range φ ∩ {w | 0 < w.im}
  have hrange : IsClosed (Set.range φ) :=
    (isCompact_range φ.continuous).isClosed
  have hcl : closure U ⊆ Set.range φ := closure_minimal inter_subset_left hrange
  let D : ℂ → ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) := fun w =>
    (((1:ℂ →L[ℂ] ℂ).smulRight (ContinuousLinearMap.id ℂ ℂ)).comp
      ((1:ℂ →L[ℂ] ℂ).smulRight (deriv F w))).restrictScalars ℝ
  apply φ.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt (t := U) (dω := D)
  · intro s hs t ht
    exact ⟨⟨(s,t), rfl⟩, hup s hs t ht⟩
  · intro w hw
    have hf := (hF w hw.2).differentiableAt.hasDerivAt.hasFDerivAt
    have hlin := ((1:ℂ →L[ℂ] ℂ).smulRight (ContinuousLinearMap.id ℂ ℂ)).hasFDerivAt (x := F w)
    have hh := (hlin.comp w hf).restrictScalars ℝ
    convert! hh.hasFDerivWithinAt using 1 <;> rfl
  · change ContinuousOn (fun w => F w • ContinuousLinearMap.id ℂ ℂ) (closure U)
    exact (hc.mono hcl).smul continuousOn_const
  · intro w hw u hu v hv
    change (u*deriv F w)*v = (v*deriv F w)*u
    ring
  · exact hsmooth

end HarperSquare.ProveEdges
