import HarperSquare.ProveWalk.AnalyticRoots
import Mathlib.Analysis.Complex.HasPrimitives

/-! Lemma 6.4(i): in one moving complex coordinate the
primitive of the dual time form is a local time coordinate. Inverting
it gives the local holomorphic solution, with the prescribed velocity. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set Metric
namespace HarperSquare.ProveWalk

lemma analytic_scalar_time_chart (V : ℂ → ℂ) (z : ℂ)
    (hV : AnalyticAt ℂ V z) (hV0 : V z ≠ 0) :
    ∃ g : ℂ → ℂ, g 0 = z ∧ AnalyticAt ℂ g 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt g (V (g t)) t := by
  have hInv : AnalyticAt ℂ (fun w => (V w)⁻¹) z := hV.inv hV0
  obtain ⟨r,hr,hI⟩ := hInv.exists_ball_analyticOnNhd
  obtain ⟨P,hP0,hP⟩ := hI.differentiableOn.isExactOn_ball.with_val_at z (0:ℂ)
  have hPa : AnalyticAt ℂ P z :=
    (show DifferentiableOn ℂ P (ball z r) from fun w hw =>
      (hP w hw).differentiableAt.differentiableWithinAt).analyticAt
        (isOpen_ball.mem_nhds (mem_ball_self hr))
  let A : ℂ × ℂ → ℂ := fun p => P p.2-p.1
  have hAa : AnalyticAt ℂ A (0,z) := (hPa.comp analyticAt_snd).sub analyticAt_fst
  have hA0 : A (0,z) = 0 := by simp [A,hP0]
  have hAd : HasDerivAt (fun w : ℂ => A (0,w)) ((V z)⁻¹) z := by
    simpa only [A,sub_zero] using hP z (mem_ball_self hr)
  obtain ⟨g,hg0,hga,hge,hgu⟩ := analytic_simple_root_complex A 0 z ((V z)⁻¹)
    hAa hA0 hAd (inv_ne_zero hV0)
  have he : (fun t => P (g t)) =ᶠ[𝓝 (0:ℂ)] (fun t => t) := by
    filter_upwards [hge] with t ht
    exact sub_eq_zero.mp ht
  have hgz : Tendsto g (𝓝 (0:ℂ)) (𝓝 z) := by
    have ht := hga.continuousAt.tendsto
    rwa [hg0] at ht
  have hball : ∀ᶠ t in 𝓝 (0:ℂ), g t ∈ ball z r :=
    hgz.eventually (show ∀ᶠ w in 𝓝 z, w ∈ ball z r from
      isOpen_ball.mem_nhds (mem_ball_self hr))
  have hn : ∀ᶠ t in 𝓝 (0:ℂ), V (g t) ≠ 0 := by
    have hn0 := hV.continuousAt.eventually_ne hV0
    exact hgz.eventually hn0
  refine ⟨g,hg0,hga,?_⟩
  filter_upwards [hga.eventually_analyticAt,hball,hn,eventually_eventually_nhds.mpr he]
    with t ht htball htne hteq
  have hg := ht.differentiableAt.hasDerivAt
  have hc := (hP (g t) htball).comp t hg
  have hteq' : (fun s => P (g s)) =ᶠ[𝓝 t] (fun s => s) := hteq
  have he' := (hc.congr_of_eventuallyEq hteq'.symm).unique (hasDerivAt_id t)
  have hd : deriv g t = V (g t) := by
    apply mul_left_cancel₀ (inv_ne_zero htne)
    simpa only [inv_mul_cancel₀ htne] using he'
  rwa [hd] at hg

end HarperSquare.ProveWalk
