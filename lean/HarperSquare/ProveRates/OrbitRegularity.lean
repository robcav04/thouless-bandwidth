import HarperSquare.Interfaces
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Proposition 8.1 Step 3: regular real-time charts on the reflection
circle, and the positive elapsed-time substitution in Proposition 8.2. -/
noncomputable section
open scoped Topology
open Filter Set MeasureTheory
namespace HarperSquare.Preprint

lemma periodic_time_substitution (F : ℝ → ℂ) (T L : ℝ) (hF : Function.Periodic F T)
    (τ : ℝ → ℝ) (H : ℝ → ℂ) (hτ : Continuous τ)
    (hd : ∀ a, HasDerivAt τ (H a).re a) (hpos : ∀ a, 0 < (H a).re)
    (hreal : ∀ a, (H a).im = 0) (hp : τ L = τ 0+T) :
    (∫ t in (0:ℝ)..T, F t) = ∫ a in (0:ℝ)..L, F (τ a)*H a := by
  -- Proposition 8.1 Step 3 / Proposition 8.2 Step 1: change from positive
  -- elapsed time to incident angle over exactly one complete period.
  have hi := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := 0) (b := L) (g := F) hτ.continuousOn (fun a _ => hd a) (fun a _ => (hpos a).le)
  rw [hp] at hi
  have hperiod := hF.intervalIntegral_add_eq (τ 0) 0
  simp only [zero_add] at hperiod
  rw [hperiod] at hi
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro a _
  have he : H a = ((H a).re:ℂ) := by
    apply Complex.ext <;> simp [hreal]
  simp only [Function.comp_apply,Complex.real_smul]
  rw [he]
  simp only [Complex.ofReal_re]
  ring

lemma holomorphic_real_deriv_im (C : ℂ → ℂ) (x : ℝ) (ha : AnalyticAt ℂ C x)
    (hr : ∀ᶠ y : ℝ in 𝓝 x, (C y).im = 0) : (deriv C x).im = 0 := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ha.differentiableAt.hasDerivAt.comp_ofReal
  have hd' : HasDerivAt (fun y : ℝ => (C y).im) (deriv C x).im x := by simpa using! hd
  have he : (fun y : ℝ => (C y).im) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := hr
  exact (hd'.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const x 0)

lemma real_cast_tendsto_punctured (x : ℝ) :
    Tendsto Complex.ofReal (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [mem_compl_iff,mem_singleton_iff,Complex.ofReal_inj] using ht

lemma meromorphicNF_analytic_of_real_bound (F : ℂ → ℂ) (x M : ℝ)
    (hF : MeromorphicNFAt F (x:ℂ))
    (hb : ∀ᶠ t : ℝ in 𝓝[≠] x, ‖F t‖ ≤ M) : AnalyticAt ℂ F (x:ℂ) := by
  -- The reflection circle lies inside the unit disk. A meromorphic pole
  -- cannot have bounded values along its real elapsed-time interval.
  rcases meromorphicNFAt_iff_analyticAt_or.mp hF with ha | ⟨_,hn,_⟩
  · exact ha
  · have ht := (tendsto_norm_cobounded_atTop.comp
      (tendsto_cobounded_of_meromorphicOrderAt_neg hn)).comp (real_cast_tendsto_punctured x)
    obtain ⟨t,hb',ht'⟩ := (hb.and (ht.eventually (eventually_gt_atTop M))).exists
    change M < ‖F (t:ℂ)‖ at ht'
    linarith

end HarperSquare.Preprint
