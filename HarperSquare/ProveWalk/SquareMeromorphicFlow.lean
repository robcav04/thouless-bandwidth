import HarperSquare.ProveWalk.SquareRawCoordinates
import HarperSquare.ProveWalk.SquareGlobalFlow

/-! Lemma 6.4(ii) and Proposition 6.5 Step 3: the
actual global quartic flow has meromorphic affine coordinates.
The local formulas use its actual time-chart inverses. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma SquareTimeChart.inverse_analytic {x : ℝ} {side : Bool} (C : SquareTimeChart x side)
    (t : ℂ) (ht : t ∈ C.chart.target) :
    AnalyticAt ℂ (fun s : ℂ => (C.chart.symm s).val) t := by
  have hd : DifferentiableOn ℂ (fun s : ℂ => (C.chart.symm s).val) C.chart.target :=
    fun s hs => (C.inverse_velocity s hs).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd C.chart.open_target t ht

lemma normalized_square_curve_meromorphic {x : ℝ} (side : Bool) (q : ℂ → Preprint.SquarePatch x)
    (t : ℂ) (hq : AnalyticAt ℂ (fun s => (q s).val) t) :
    MeromorphicAt (fun s => (normalizedSquarePatch x (side,q s)).1) t ∧
      MeromorphicAt (fun s => (normalizedSquarePatch x (side,q s)).2) t := by
  have hu := (show AnalyticAt ℂ (fun s => (q s).val.1) t from analyticAt_fst.comp hq).meromorphicAt
  have hR := (show AnalyticAt ℂ (fun s => (q s).val.2) t from analyticAt_snd.comp hq).meromorphicAt
  cases side
  · exact ⟨hu.inv,hR.div (hu.pow 2)⟩
  · exact ⟨hu,hR⟩

lemma SquareFlowModel.raw_meromorphic_zero {x : ℝ} (M : SquareFlowModel x)
    (hx : 0 < |x| ∧ |x| < 1) (p : Preprint.SquareCurve x) :
    MeromorphicAt (fun t : ℂ => (squareRawCoordinates x (M.flow.act t p)).1) 0 ∧
      MeromorphicAt (fun t : ℂ => (squareRawCoordinates x (M.flow.act t p)).2) 0 := by
  obtain ⟨D,hp⟩ := square_curve_time_chart_at x hx p
  have ht := D.chart.map_source hp
  have hline : AnalyticAt ℂ (fun t : ℂ => D.chart p+t) 0 := by fun_prop
  have hinv := D.affine.inverse_analytic (D.chart p) (D.target ht)
  have han : AnalyticAt ℂ (fun t : ℂ => (D.affine.chart.symm (D.chart p+t)).val) 0 := by
    simpa only [add_zero] using! AnalyticAt.comp (f := fun t : ℂ => D.chart p+t)
      (g := fun t : ℂ => (D.affine.chart.symm t).val) (x := 0) (by simpa only [add_zero] using hinv) hline
  have hmer := normalized_square_curve_meromorphic D.side
    (fun t : ℂ => D.affine.chart.symm (D.chart p+t)) 0 han
  have htarget : ∀ᶠ t : ℂ in 𝓝 0, D.chart p+t ∈ D.chart.target :=
    hline.continuousAt.preimage_mem_nhds (by simpa only [add_zero] using D.chart.open_target.mem_nhds ht)
  have heq : (fun t : ℂ => squareRawCoordinates x (M.flow.act t p)) =ᶠ[𝓝 0]
      (fun t : ℂ => normalizedSquarePatch x (D.side,D.affine.chart.symm (D.chart p+t))) := by
    filter_upwards [M.time_spec D p hp,htarget] with t hflow htar
    rw [hflow,D.inverse _ htar]
    rfl
  exact ⟨hmer.1.congr ((heq.fun_comp Prod.fst).symm.filter_mono nhdsWithin_le_nhds),
    hmer.2.congr ((heq.fun_comp Prod.snd).symm.filter_mono nhdsWithin_le_nhds)⟩

lemma SquareFlowModel.raw_meromorphic {x : ℝ} (M : SquareFlowModel x)
    (hx : 0 < |x| ∧ |x| < 1) (p : Preprint.SquareCurve x) :
    MeromorphicOn (fun t : ℂ => (squareRawCoordinates x (M.flow.act t p)).1) univ ∧
      MeromorphicOn (fun t : ℂ => (squareRawCoordinates x (M.flow.act t p)).2) univ := by
  have heq (s : ℂ) : (fun t : ℂ => M.flow.act (t+s) p) =
      (fun t : ℂ => M.flow.act t (M.flow.act s p)) := funext (fun t => M.flow.add t s p)
  constructor
  · intro s _
    have h := (M.raw_meromorphic_zero hx (M.flow.act s p)).1
    simp_rw [← M.flow.add] at h
    have hh := (meromorphicAt_comp_add_const_iff_meromorphicAt
      (f := fun t : ℂ => (squareRawCoordinates x (M.flow.act t p)).1) (x := 0) (c := s)).mp h
    simpa only [zero_add] using hh
  · intro s _
    have h := (M.raw_meromorphic_zero hx (M.flow.act s p)).2
    simp_rw [← M.flow.add] at h
    have hh := (meromorphicAt_comp_add_const_iff_meromorphicAt
      (f := fun t : ℂ => (squareRawCoordinates x (M.flow.act t p)).2) (x := 0) (c := s)).mp h
    simpa only [zero_add] using hh

lemma SquareFlowModel.raw_z_meromorphic {x : ℝ} (M : SquareFlowModel x)
    (hx : 0 < |x| ∧ |x| < 1) (p : Preprint.SquareCurve x) :
    MeromorphicOn (fun t : ℂ => squareRawZ x (M.flow.act t p)) univ := by
  obtain ⟨hu,hR⟩ := M.raw_meromorphic hx p
  intro t ht
  exact (((MeromorphicAt.const (2*(x:ℂ)) t).mul (hu t ht)).sub
    ((MeromorphicAt.const Complex.I t).mul (hR t ht))).div
    ((MeromorphicAt.const 1 t).add ((hu t ht).pow 2))

end HarperSquare.ProveWalk


