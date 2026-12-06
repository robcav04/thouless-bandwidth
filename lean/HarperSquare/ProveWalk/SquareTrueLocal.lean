import HarperSquare.ProveWalk.SquareMeromorphicFlow
import HarperSquare.ProveWalk.SquareTrueTimeCharts

/-! Lemma 6.4(ii), used at the common physical point in
Proposition 6.5 Step 3: actual finite-patch coordinates for the global
quartic flow. Their analytic inverse is the elapsed-time trajectory. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma square_raw_side_true (x : ℝ) (side : Bool) (hs : side = true)
    (p : Preprint.SquarePatch x) :
    squareRawCoordinates x (Preprint.squarePatchMap x side p) = p.val := by
  subst side
  exact square_raw_true x p

lemma SquareFlowModel.true_local_curve {x : ℝ} (M : SquareFlowModel x)
    (hx : 0 < |x| ∧ |x| < 1) (p : Preprint.SquarePatch x) :
    ∃ q : ℂ → Preprint.SquarePatch x,
      AnalyticAt ℂ (fun t => (q t).val) 0 ∧ q 0 = p ∧
      (fun t : ℂ => squareRawCoordinates x (M.flow.act t (Preprint.squarePatchMap x true p)))
        =ᶠ[𝓝 0] (fun t => (q t).val) ∧
      ∀ᶠ t : ℂ in 𝓝 0, AnalyticAt ℂ (fun s => (q s).val) t ∧
        HasDerivAt (fun s => (q s).val) (Preprint.squareVelocity x true (q t).val) t := by
  let P := Preprint.squarePatchMap x true p
  obtain ⟨D,hs,hP⟩ := true_curve_time_chart_at x hx p
  let q : ℂ → Preprint.SquarePatch x := fun t => D.affine.chart.symm (D.chart P+t)
  have ht := D.chart.map_source hP
  have hline : AnalyticAt ℂ (fun t : ℂ => D.chart P+t) 0 := by fun_prop
  have hqa : AnalyticAt ℂ (fun t => (q t).val) 0 := by
    exact AnalyticAt.comp (f := fun t : ℂ => D.chart P+t)
      (g := fun t : ℂ => (D.affine.chart.symm t).val) (x := 0)
      (by simpa only [add_zero] using D.affine.inverse_analytic (D.chart P) (D.target ht)) hline
  have htarget : ∀ᶠ t : ℂ in 𝓝 0, D.chart P+t ∈ D.chart.target :=
    hline.continuousAt.preimage_mem_nhds (by simpa only [add_zero] using D.chart.open_target.mem_nhds ht)
  have heq : (fun t : ℂ => squareRawCoordinates x (M.flow.act t P)) =ᶠ[𝓝 0]
      (fun t => (q t).val) := by
    filter_upwards [M.time_spec D P hP,htarget] with t hflow htar
    rw [hflow,D.inverse _ htar]
    exact square_raw_side_true x D.side hs _
  have hq0 : q 0 = p := by
    apply Subtype.ext
    have h := heq.eq_of_nhds
    rw [M.flow.zero,square_raw_true] at h
    exact h.symm
  refine ⟨q,hqa,hq0,heq,?_⟩
  filter_upwards [htarget,hqa.eventually_analyticAt] with t htar ha
  refine ⟨ha,?_⟩
  have hv := D.affine.inverse_velocity (D.chart P+t) (D.target htar)
  have hl : HasDerivAt (fun s : ℂ => D.chart P+s) 1 t := by
    simpa only [add_comm] using! (hasDerivAt_id t).add_const (D.chart P)
  have hc := hv.scomp t hl
  have he : Preprint.squareVelocity x D.side (q t).val = Preprint.squareVelocity x true (q t).val :=
    congrArg (fun side => Preprint.squareVelocity x side (q t).val) hs
  simpa only [Function.comp_def,one_smul,he,q] using hc

end HarperSquare.ProveWalk
