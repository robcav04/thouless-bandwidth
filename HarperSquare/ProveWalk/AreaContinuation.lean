import HarperSquare.ProveWalk.LogarithmicArea
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Analytic regularity of the logarithmic area coefficient in
Proposition 6.2: nonzero analytic coordinates give an analytic two-form
coefficient, used by the rational identity's analytic-germ evaluation. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.ProveWalk

lemma areaCoefficient_analytic (a b : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (ha : AnalyticAt ℂ a p) (hb : AnalyticAt ℂ b p) (ha0 : a p ≠ 0) (hb0 : b p ≠ 0) :
    AnalyticAt ℂ (areaCoefficient a b) p := by
  have ha1 : AnalyticAt ℂ (fun s => fderiv ℂ a s (1,0)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)).analyticAt _).comp ha.fderiv
  have ha2 : AnalyticAt ℂ (fun s => fderiv ℂ a s (0,1)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp ha.fderiv
  have hb1 : AnalyticAt ℂ (fun s => fderiv ℂ b s (1,0)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)).analyticAt _).comp hb.fderiv
  have hb2 : AnalyticAt ℂ (fun s => fderiv ℂ b s (0,1)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp hb.fderiv
  exact ((ha1.mul hb2).sub (ha2.mul hb1)).div (ha.mul hb) (mul_ne_zero ha0 hb0)

end HarperSquare.ProveWalk
