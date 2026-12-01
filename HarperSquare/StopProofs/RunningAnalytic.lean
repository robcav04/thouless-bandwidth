import HarperSquare.StopProofs.TransferStop
import HarperSquare.StopProofs.OneSite

noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.StopProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma rapidity_analytic (k : ℝ) (hk : Real.sin k≠0) : AnalyticAt ℝ rapidity k := by
  have hh : Real.sin (k/2)≠0 := by
    intro h
    apply hk
    rw [show k=k/2+k/2 by ring,Real.sin_add,h]
    ring
  have ha : AnalyticAt ℝ (fun k : ℝ => k/2) k := analyticAt_id.div_const
  exact (Real.analyticAt_cos.comp ha).div (Real.analyticAt_sin.comp ha) hh

end HarperSquare.StopProofs
