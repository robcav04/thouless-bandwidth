import HarperSquare.StopProofs.MatrixAnalytic
import HarperSquare.StopProofs.TickAlgebra

noncomputable section
open scoped Matrix.Norms.Elementwise Topology
open Matrix
namespace HarperSquare.StopProofs

lemma pulse_analytic (f : Flux) (A : Block f) : AnalyticAt ℝ (pulse f A) 0 := by
  have hh : AnalyticAt ℝ (fun k : ℝ => k/2) 0 := analyticAt_id.div_const
  have hc : AnalyticAt ℝ (fun k : ℝ => (Real.cos (k/2):ℂ)) 0 :=
    (Complex.ofRealCLM.analyticAt _).comp (Real.analyticAt_cos.comp hh)
  have hs : AnalyticAt ℝ (fun k : ℝ => (Real.sin (k/2):ℂ)) 0 :=
    (Complex.ofRealCLM.analyticAt _).comp (Real.analyticAt_sin.comp hh)
  exact (hc.smul analyticAt_const).add ((hs.mul analyticAt_const).smul analyticAt_const)

lemma tick_analytic (f : Flux) (a b : ℝ) : AnalyticAt ℝ (tick f a b) 0 := by
  exact matrix_mul_analytic
    (matrix_mul_analytic (pulse_analytic f (blockU f a)) (pulse_analytic f (blockV f b)))
    analyticAt_const

lemma tick_dslope_analytic (f : Flux) (a b : ℝ) :
    AnalyticAt ℝ (dslope (tick f a b) 0) 0 := by
  obtain ⟨p,hp⟩ := tick_analytic f a b
  exact hp.has_fpower_series_dslope_fslope.analyticAt

end HarperSquare.StopProofs
