import HarperSquare.ExampleProofs.Meromorphic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Meromorphic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-! The x=0 degeneration of Example 7.4 is the elementary cotangent.
Its reciprocal is tan, with no elliptic continuation construction. -/
set_option autoImplicit false
noncomputable section
open Set
namespace HarperSquare.PoissonSteps

theorem zero_tangent_data :
    ∃ T : ℂ → ℂ, MeromorphicNFOn T univ ∧ AnalyticAt ℂ T 0 ∧ T 0=0 ∧
      HasDerivAt T 1 0 ∧
      ∀ t, AnalyticAt ℂ T t → deriv (deriv T) t=2*T t+2*T t^3 := by
  have ha : AnalyticAt ℂ Complex.tan 0 := by
    exact Complex.analyticAt_sin.div Complex.analyticAt_cos (by simp)
  refine ⟨Complex.tan,Complex.meromorphicNFOn_tan,ha,by simp,?_,?_⟩
  · simpa using Complex.hasDerivAt_tan (x:=0) (by simp)
  · intro t ht
    have hn : Complex.cos t≠0 := Complex.differentiableAt_tan.mp ht.differentiableAt
    rw [show deriv Complex.tan=(fun t => 1/Complex.cos t^2) from funext Complex.deriv_tan]
    have hd : HasDerivAt (fun t => 1/Complex.cos t^2)
        (2*Complex.sin t/Complex.cos t^3) t := by
      convert! (hasDerivAt_const t (1:ℂ)).div ((Complex.hasDerivAt_cos t).pow 2)
        (pow_ne_zero 2 hn) using 1
      simp only [Pi.pow_apply,Nat.reduceSub,pow_one]
      field_simp [hn] <;> ring
    rw [hd.deriv]
    simp only [Complex.tan_eq_sin_div_cos]
    field_simp [hn]
    linear_combination -Complex.sin t*(Complex.sin_sq_add_cos_sq t)

end HarperSquare.PoissonSteps
