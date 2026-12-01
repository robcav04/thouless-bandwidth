import HarperSquare.LayerProofs.Algebra
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial

noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.LayerProofs

theorem iteratedDeriv_restrict_real (h : ℂ → ℂ) (x : ℝ) (n : ℕ)
    (hh : AnalyticAt ℂ h x) :
    iteratedDeriv n (fun t : ℝ => h t) x = iteratedDeriv n h x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    have he : deriv (fun t : ℝ => h t) =ᶠ[𝓝 x] (fun t : ℝ => deriv h t) := by
      have hcast : Tendsto Complex.ofReal (𝓝 x) (𝓝 (x:ℂ)) :=
        Complex.continuous_ofReal.continuousAt
      filter_upwards [hcast.eventually hh.eventually_analyticAt] with t ht
      exact ht.differentiableAt.hasDerivAt.comp_ofReal.deriv
    rw [he.iteratedDeriv_eq n]
    exact ih (deriv h) x hh.deriv

theorem real_taylor_complexCoeff (h : ℂ → ℂ) (n : ℕ) (hh : AnalyticAt ℂ h 0) :
    taylor (fun t : ℝ => h t) n = complexCoeff h n := by
  unfold taylor complexCoeff
  rw [iteratedDeriv_restrict_real h 0 n (by simpa using hh)]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero,div_eq_mul_inv]
  ring

end HarperSquare.LayerProofs
