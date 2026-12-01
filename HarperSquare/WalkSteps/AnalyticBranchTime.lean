import HarperSquare.WalkSteps.JointSlope
import HarperSquare.StopProofs.BranchCharts

/-! Proposition 3.1: elapsed time from the level derivative of
z = s + k g(k,t)/4, as used in the analytic stopped clock charts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter
namespace HarperSquare.WalkSteps

def levelFactorTime (f : Flux) (s : ℂ) (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  -(f.q:ℝ)/StopProofs.sineQuotient p.1 *
    (directionalPartial g (0,1) p/(Complex.I*StopProofs.factorZ s g p)).re

lemma levelFactorTime_analytic (f : Flux) (s : ℂ) (g : ℝ × ℝ → ℂ) (t : ℝ)
    (hs : s≠0) (hg : AnalyticAt ℝ g (0,t)) :
    AnalyticAt ℝ (levelFactorTime f s g) (0,t) := by
  have hz := StopProofs.factorZ_analytic s hg
  have hGt := partial_analytic g (0,1) (0,t) hg
  have hden := (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ => Complex.I) (0,t)).mul hz
  have hc := hGt.div hden (by simpa only [Pi.mul_apply, StopProofs.factorZ_zero] using mul_ne_zero Complex.I_ne_zero hs)
  have hRe := (Complex.reCLM.analyticAt _).comp hc
  have hη := StopProofs.sineQuotient_analytic.comp_of_eq
    (analyticAt_fst : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) (0,t)) rfl
  exact ((analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × ℝ => -(f.q:ℝ)) (0,t)).div hη
    (by simp [StopProofs.sineQuotient_zero])).mul hRe

lemma levelFactorTime_zero (f : Flux) (s : ℂ) (g : ℝ × ℝ → ℂ) (t d : ℝ)
    (hs : s≠0) (hd : d≠0) (hGt : directionalPartial g (0,1) (0,t)=(d:ℂ)⁻¹) :
    levelFactorTime f s g (0,t)=
      -(4*f.q:ℝ)*((4*Complex.I*s*(d:ℂ))⁻¹).re := by
  have he : (d:ℂ)⁻¹/(Complex.I*s)=4*(4*Complex.I*s*(d:ℂ))⁻¹ := by
    field_simp [Complex.I_ne_zero,hs,Complex.ofReal_ne_zero.mpr hd]
    <;> ring
  simp only [levelFactorTime, StopProofs.sineQuotient_zero, div_one,
    StopProofs.factorZ_zero, hGt, he, Complex.mul_re]
  norm_num
  ring

lemma levelFactorTime_running (f : Flux) (s : ℂ) (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hk : Real.sin p.1≠0)
    (hphase : 1/Dtheta f (rapidity p.1) (StopProofs.factorZ s g p) =
      (p.1:ℂ)*(directionalPartial g (0,1) p/(Complex.I*StopProofs.factorZ s g p))/4) :
    levelFactorTime f s g p=elapsedSlope f p.1 (StopProofs.factorZ s g p) := by
  have hk0 : p.1≠0 := by intro h; simp [h] at hk
  have hη : StopProofs.sineQuotient p.1≠0 := by
    intro h
    have hh := StopProofs.sineQuotient_identity p.1
    simp [h] at hh
    exact hk hh.symm
  have hre : phaseSlope f p.1 (StopProofs.factorZ s g p)=
      p.1*(directionalPartial g (0,1) p/(Complex.I*StopProofs.factorZ s g p)).re/4 := by
    rw [phaseSlope,hphase]
    simp [Complex.mul_re, Complex.div_ofNat_re]
  rw [elapsedSlope,hre,← StopProofs.sineQuotient_identity p.1]
  unfold levelFactorTime
  field_simp [hk0,hη]
  <;> ring

end HarperSquare.WalkSteps
