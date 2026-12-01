import HarperSquare.Core
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin

/-! Extending the analytic stopped branches in Proposition 7.2, Step 1,
from their real parameter germs to holomorphic parameter germs. The same
one-variable power-series coefficients have the same convergence radius. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HarperSquare.ProveFlow

def complexifySeries (p : FormalMultilinearSeries ℝ ℝ ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p n (fun _ => 1))

theorem complexifySeries_norm (p : FormalMultilinearSeries ℝ ℝ ℂ) (n : ℕ) :
    ‖complexifySeries p n‖ = ‖p n‖ := by
  rw [complexifySeries,ContinuousMultilinearMap.norm_mkPiRing]
  have he := congrArg norm (p n).mkPiRing_apply_one_eq_self
  simpa only [ContinuousMultilinearMap.norm_mkPiRing] using he

theorem complexifySeries_radius (p : FormalMultilinearSeries ℝ ℝ ℂ) :
    (complexifySeries p).radius = p.radius := by
  simp only [FormalMultilinearSeries.radius,complexifySeries_norm]

theorem complexifySeries_real_term (p : FormalMultilinearSeries ℝ ℝ ℂ) (n : ℕ) (r : ℝ) :
    complexifySeries p n (fun _ => (r:ℂ)) = p n (fun _ => r) := by
  rw [complexifySeries,← (p n).mkPiRing_apply_one_eq_self]
  simp [Complex.real_smul]

theorem complexifySeries_real_sum (p : FormalMultilinearSeries ℝ ℝ ℂ) (r : ℝ) :
    (complexifySeries p).sum (r:ℂ) = p.sum r := by
  apply tsum_congr
  intro n
  exact complexifySeries_real_term p n r

/-- The analytic stopped branch can be used on a complex coordinate disk,
with exactly its original real germ. -/
theorem real_analytic_germ_complex_extension (f : ℝ → ℂ) (hf : AnalyticAt ℝ f 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ (fun r : ℝ => F r) =ᶠ[𝓝 0] f := by
  obtain ⟨p,r,hp⟩ := hf
  let q := complexifySeries p
  have hq : 0 < q.radius := by
    rw [complexifySeries_radius]
    exact hp.r_pos.trans_le hp.r_le
  refine ⟨q.sum,(q.hasFPowerSeriesOnBall hq).analyticAt,?_⟩
  have hb : Metric.eball (0:ℝ) r ∈ 𝓝 0 := Metric.isOpen_eball.mem_nhds
    (by simpa only [Metric.mem_eball,edist_self] using hp.r_pos)
  filter_upwards [hb] with t ht
  rw [complexifySeries_real_sum]
  simpa only [zero_add] using (hp.sum ht).symm

end HarperSquare.ProveFlow
