import HarperSquare.StopProofs.LocalAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Proposition 3.1: differentiate the joint analytic branch in level.
The equality of the two mixed derivatives is the formal content of
"differentiating in t" in the printed proof. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter
namespace HarperSquare.WalkSteps

def directionalPartial (z : ℝ × ℝ → ℂ) (v p : ℝ × ℝ) : ℂ := fderiv ℝ z p v

lemma partial_analytic (z : ℝ × ℝ → ℂ) (v p : ℝ × ℝ)
    (hz : AnalyticAt ℝ z p) : AnalyticAt ℝ (directionalPartial z v) p :=
  ((ContinuousLinearMap.apply ℝ ℂ v).analyticAt _).comp hz.fderiv

lemma joint_level_slope (z : ℝ × ℝ → ℂ) (energy : ℝ → ℝ) (t : ℝ) (s : ℂ)
    (hz : AnalyticAt ℝ z (0,t)) (he : AnalyticAt ℝ energy t)
    (hstop : ∀ᶠ v in 𝓝 t, z (0,v)=s)
    (hslope : ∀ᶠ v in 𝓝 t,
      HasDerivAt (fun k => z (k,v)) ((energy v:ℂ)/4) 0) :
    Tendsto (fun k : ℝ => (k:ℂ)⁻¹ * directionalPartial z (0,1) (k,t))
      (𝓝[≠] (0:ℝ)) (𝓝 (((deriv energy t:ℝ):ℂ)/4)) := by
  let H : ℝ × ℝ → ℂ := directionalPartial z (0,1)
  let K : ℝ × ℝ → ℂ := directionalPartial z (1,0)
  have hH := partial_analytic z (0,1) (0,t) hz
  have hK := partial_analytic z (1,0) (0,t) hz
  have hline : HasDerivAt (fun v => z (0,v)) (H (0,t)) t := by
    simpa only [Function.comp_def, H, directionalPartial] using
      hz.differentiableAt.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t))
  have hstop' : (fun v => z (0,v)) =ᶠ[𝓝 t] (fun _ => s) := hstop
  have hH0 : H (0,t)=0 :=
    (hline.congr_of_eventuallyEq hstop'.symm).unique (hasDerivAt_const t s)
  have heq : (fun v => K (0,v)) =ᶠ[𝓝 t] (fun v => (energy v:ℂ)/4) := by
    have hm : Tendsto (fun v : ℝ => ((0:ℝ),v)) (𝓝 t) (𝓝 (0,t)) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto
    filter_upwards [hslope,hm.eventually hz.eventually_analyticAt] with v hs ha
    have hk : HasDerivAt (fun k => z (k,v)) (K (0,v)) 0 := by
      simpa only [Function.comp_def, K, directionalPartial, id_eq] using
        ha.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) v))
    exact hk.unique hs
  have hdK : HasDerivAt (fun v => K (0,v)) (directionalPartial K (0,1) (0,t)) t := by
    simpa only [Function.comp_def, directionalPartial, K] using
      hK.differentiableAt.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t))
  have hDK : directionalPartial K (0,1) (0,t)=((deriv energy t:ℝ):ℂ)/4 :=
    (hdK.congr_of_eventuallyEq heq.symm).unique (he.differentiableAt.hasDerivAt.ofReal_comp.div_const 4)
  have hsym : directionalPartial H (1,0) (0,t)=directionalPartial K (0,1) (0,t) := by
    have h1 := (ContinuousLinearMap.apply ℝ ℂ ((0,1):ℝ × ℝ)).hasFDerivAt.comp (0,t)
      hz.fderiv.differentiableAt.hasFDerivAt
    have h2 := (ContinuousLinearMap.apply ℝ ℂ ((1,0):ℝ × ℝ)).hasFDerivAt.comp (0,t)
      hz.fderiv.differentiableAt.hasFDerivAt
    change HasFDerivAt H _ (0,t) at h1
    change HasFDerivAt K _ (0,t) at h2
    change fderiv ℝ H (0,t) (1,0)=fderiv ℝ K (0,t) (0,1)
    rw [h1.fderiv,h2.fderiv]
    exact ((hz.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)) (1,0) (0,1)
  have hdH : HasDerivAt (fun k => H (k,t)) (((deriv energy t:ℝ):ℂ)/4) 0 := by
    have hh : HasDerivAt (fun k => H (k,t)) (directionalPartial H (1,0) (0,t)) 0 := by
      simpa only [Function.comp_def, directionalPartial, H, id_eq] using
        hH.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) t))
    rw [hsym,hDK] at hh
    exact hh
  convert hdH.tendsto_slope using 1
  funext k
  simp only [slope_def_module, sub_zero, hH0, Complex.real_smul,
    Complex.ofReal_inv, H]

end HarperSquare.WalkSteps
