import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic

/-! Proposition 6.5, Step 2: complex continuation of the
real analytic physical branches. A real one-variable power series with
complex coefficients has the same scalar coefficients over the complex
field, and at least the original radius of convergence. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

def complexifiedSeries (p : FormalMultilinearSeries ℝ ℝ ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => p n (fun _ => 1))

lemma complexifiedSeries_radius (p : FormalMultilinearSeries ℝ ℝ ℂ) :
    p.radius ≤ (complexifiedSeries p).radius := by
  apply FormalMultilinearSeries.radius_le_of_le
  intro n
  rw [complexifiedSeries,FormalMultilinearSeries.ofScalars_norm]
  simpa only [norm_one,Finset.prod_const_one,mul_one] using
    (p n).le_opNorm (fun _ => (1:ℝ))

lemma complexifiedSeries_term (p : FormalMultilinearSeries ℝ ℝ ℂ) (n : ℕ) (t : ℝ) :
    complexifiedSeries p n (fun _ => (t:ℂ)) = p n (fun _ => t) := by
  have he := (p n).map_smul_univ (fun _ => t) (fun _ => (1:ℝ))
  simp only [smul_eq_mul,mul_one,Finset.prod_const,Finset.card_fin] at he
  rw [complexifiedSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,he]
  simp only [Complex.real_smul,Complex.ofReal_pow]
  ring

/-- A scalar holomorphic germ extending the given real analytic germ.
The subsequent compact-strip construction glues these germs on overlaps. -/
lemma analyticAt_complex_extension (f : ℝ → ℂ) (x : ℝ) (hf : AnalyticAt ℝ f x) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x:ℂ) ∧
      (fun t : ℝ => F t) =ᶠ[𝓝 x] f := by
  obtain ⟨p,r,hp⟩ := hf
  let q := complexifiedSeries p
  have hqpos : 0 < q.radius := lt_of_lt_of_le hp.radius_pos (complexifiedSeries_radius p)
  let F : ℂ → ℂ := fun z => q.sum (z-x)
  refine ⟨F,?_,?_⟩
  · have ha : AnalyticAt ℂ q.sum ((x:ℂ)-(x:ℂ)) := by
      simpa only [sub_self] using (q.hasFPowerSeriesOnBall hqpos).analyticAt
    exact AnalyticAt.comp (f := fun z : ℂ => z-(x:ℂ)) ha
      (analyticAt_id.sub analyticAt_const)
  · have hball : Metric.eball x r ∈ 𝓝 x := Metric.eball_mem_nhds x hp.r_pos
    filter_upwards [hball] with t ht
    have hsum := hp.hasSum_sub ht
    have hc : (t-x:ℝ) ∈ Metric.eball (0:ℝ) q.radius :=
      Metric.eball_subset_eball (hp.r_le.trans (complexifiedSeries_radius p))
        (by simpa only [Metric.mem_eball,edist_dist,dist_eq_norm,sub_zero] using ht)
    have hqc : ((t-x:ℝ):ℂ) ∈ Metric.eball (0:ℂ) q.radius := by
      simpa only [Metric.mem_eball,edist_dist,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
        using hc
    have he : (fun n => q n (fun _ => ((t-x:ℝ):ℂ))) =
        (fun n => p n (fun _ => t-x)) := by
      funext n
      exact complexifiedSeries_term p n (t-x)
    have hsumq := q.hasSum hqc
    rw [he] at hsumq
    have hv := hsumq.unique hsum
    simpa only [F,Complex.ofReal_sub] using hv

end HarperSquare.ProveWalk
