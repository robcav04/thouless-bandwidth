import HarperSquare.LayerProofs.Symmetry
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace HarperSquare.LayerProofs

theorem analytic_inverse_at_simple_zero (F : ℂ → ℂ) (a : ℂ)
    (ha : AnalyticAt ℂ F a) (h0 : F a = 0) (hd : deriv F a ≠ 0) :
    ∃ z : ℂ → ℂ, AnalyticAt ℂ z 0 ∧ z 0 = a ∧ ∀ᶠ t in 𝓝 0, F (z t) = t := by
  have hs := ha.hasStrictDerivAt
  have he := hs.hasStrictFDerivAt_equiv hd
  let H := he.toOpenPartialHomeomorph F
  have hA : AnalyticAt ℂ H.symm (F a) :=
    H.analyticAt_symm' he.mem_toOpenPartialHomeomorph_source ha he.hasFDerivAt.fderiv
  refine ⟨H.symm,?_,?_,?_⟩
  · simpa only [h0] using hA
  · have hHa : H a = 0 := h0
    rw [← hHa]
    exact H.left_inv he.mem_toOpenPartialHomeomorph_source
  · simpa only [h0, HasStrictFDerivAt.localInverse_def] using he.eventually_right_inverse

end HarperSquare.LayerProofs
