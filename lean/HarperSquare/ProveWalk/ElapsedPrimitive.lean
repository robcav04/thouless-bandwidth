import HarperSquare.ProveWalk.ComplexGerms
import HarperSquare.ProveWalk.ScalarTimeNeighborhoods
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Proposition 7.3 Step 2: the actual integral of an
analytic nonzero physical speed is an analytic elapsed-time coordinate.
Local dual-time charts identify its analytic germ with that integral. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter Metric MeasureTheory
namespace HarperSquare.ProveWalk

def elapsedPrimitive (speed : ℝ → ℝ) (a k : ℝ) : ℝ := ∫ s in a..k, speed s

lemma elapsed_primitive_derivative (speed : ℝ → ℝ) (hc : Continuous speed) (a k : ℝ) :
    HasDerivAt (elapsedPrimitive speed a) (speed k) k :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a k)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma elapsed_primitive_analytic (speed : ℝ → ℝ) (ha : ∀ k, AnalyticAt ℝ speed k)
    (hne : ∀ k, speed k ≠ 0) (a k : ℝ) : AnalyticAt ℝ (elapsedPrimitive speed a) k := by
  have hc : Continuous speed := continuous_iff_continuousAt.mpr (fun k => (ha k).continuousAt)
  let T := elapsedPrimitive speed a
  have hT : ∀ r, HasDerivAt T (speed r) r := elapsed_primitive_derivative speed hc a
  have hsa : AnalyticAt ℝ (fun r : ℝ => (speed r:ℂ)) k :=
    (Complex.ofRealCLM.analyticAt _).comp (ha k)
  obtain ⟨S⟩ := exists_complexExtension (fun r : ℝ => (speed r:ℂ)) k hsa
  have hS : AnalyticAt ℂ S.fn (k:ℂ) := S.analytic _ (mem_ball_self S.positive)
  have hSvalue : S.fn (k:ℂ) = (speed k:ℂ) := S.agrees k (mem_ball_self S.positive)
  have hS0 : S.fn (k:ℂ) ≠ 0 := by rw [hSvalue]; exact Complex.ofReal_ne_zero.mpr (hne k)
  let V : ℂ → ℂ := fun z => (S.fn z)⁻¹
  obtain ⟨P,hPk,hPzero,hPdata,hPinv⟩ := scalar_time_chart_neighborhood V (k:ℂ)
    (hS.inv hS0) (inv_ne_zero hS0)
  have hPnear : ∀ᶠ r : ℝ in 𝓝 k, (r:ℂ) ∈ P.source :=
    Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (P.open_source.mem_nhds hPk)
  have hnear : ∀ᶠ r : ℝ in 𝓝 k, (r:ℂ) ∈ P.source ∧ r ∈ ball k S.radius :=
    hPnear.and (ball_mem_nhds k S.positive)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hnear
  let A : ℝ → ℂ := fun r => P (r:ℂ)+(T k:ℂ)
  let B : ℝ → ℂ := fun r => (T r:ℂ)
  have hA : ∀ r ∈ ball k δ, HasDerivAt A (speed r:ℂ) r := by
    intro r hr
    have hP : HasDerivAt P (S.fn (r:ℂ)) (r:ℂ) := by
      simpa only [V,inv_inv] using (hPdata (r:ℂ) (hδsub hr).1).2.2.2
    have hR := hP.comp_ofReal
    rw [S.agrees r (hδsub hr).2] at hR
    exact hR.add_const (T k:ℂ)
  have hB : ∀ r, HasDerivAt B (speed r:ℂ) r := fun r => (hT r).ofReal_comp
  have hAd : DifferentiableOn ℝ A (ball k δ) :=
    fun r hr => (hA r hr).differentiableAt.differentiableWithinAt
  have hBd : DifferentiableOn ℝ B (ball k δ) :=
    fun r _ => (hB r).differentiableAt.differentiableWithinAt
  have heq : EqOn A B (ball k δ) := isOpen_ball.eqOn_of_deriv_eq
    (convex_ball k δ).isPreconnected hAd hBd
    (fun r hr => (hA r hr).deriv.trans (hB r).deriv.symm)
    (mem_ball_self hδ) (by dsimp only [A,B]; rw [hPzero,zero_add])
  have heqg : A =ᶠ[𝓝 k] B := by
    filter_upwards [ball_mem_nhds k hδ] with r hr
    exact heq hr
  have hPaC : AnalyticAt ℂ P (k:ℂ) := (hPdata (k:ℂ) hPk).2.2.1
  have hPaR : AnalyticAt ℝ P (k:ℂ) := hPaC.restrictScalars
  have hPAR : AnalyticAt ℝ (fun r : ℝ => P (r:ℂ)) k :=
    AnalyticAt.comp (f := fun r : ℝ => (r:ℂ)) (g := P) (x := k) hPaR
      (Complex.ofRealCLM.analyticAt k)
  have hBA : AnalyticAt ℝ B k := (hPAR.add analyticAt_const).congr heqg
  have hreal : AnalyticAt ℝ (fun r : ℝ => Complex.re (B r)) k :=
    (Complex.reCLM.analyticAt _).comp hBA
  simpa only [B,Complex.ofReal_re,T] using hreal

end HarperSquare.ProveWalk
