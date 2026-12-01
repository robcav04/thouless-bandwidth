import HarperSquare.ProveWalk.QuarticTimeAll
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Lemma 6.4(ii): lift the actual affine time charts
through the open patch embeddings to the compact quartic curve.
The inverse and source formulas keep the concrete affine trajectories
available when checking overlap agreement and integrating image paths. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

structure SquareCurveTimeChart (x : ℝ) where
  side : Bool
  affine : SquareTimeChart x side
  chart : OpenPartialHomeomorph (Preprint.SquareCurve x) ℂ
  source_lift : ∀ P ∈ chart.source, ∃ q ∈ affine.chart.source,
    Preprint.squarePatchMap x side q = P ∧ chart P = affine.chart q
  represents : ∀ q ∈ affine.chart.source,
    chart (Preprint.squarePatchMap x side q) = affine.chart q
  target : chart.target ⊆ affine.chart.target
  inverse : ∀ t ∈ chart.target,
    chart.symm t = Preprint.squarePatchMap x side (affine.chart.symm t)

lemma lift_square_time_chart (x : ℝ) (side : Bool) (C : SquareTimeChart x side)
    (hEmb : Topology.IsOpenEmbedding (Preprint.squarePatchMap x side))
    (p : Preprint.SquarePatch x) (hp : p ∈ C.chart.source) :
    ∃ D : SquareCurveTimeChart x, D.side = side ∧
      Preprint.squarePatchMap x side p ∈ D.chart.source := by
  letI : Nonempty (Preprint.SquarePatch x) := ⟨p⟩
  let E := hEmb.toOpenPartialHomeomorph (Preprint.squarePatchMap x side)
  have hEq : (E : Preprint.SquarePatch x → Preprint.SquareCurve x) =
      Preprint.squarePatchMap x side := hEmb.toOpenPartialHomeomorph_apply _
  have hEleft (q : Preprint.SquarePatch x) : E.symm (Preprint.squarePatchMap x side q) = q := by
    have he := E.left_inv (show q ∈ E.source from Set.mem_univ q)
    simpa only [hEq] using he
  let e := E.symm.trans C.chart
  have hlift : ∀ P ∈ e.source, ∃ q ∈ C.chart.source,
      Preprint.squarePatchMap x side q = P ∧ e P = C.chart q := by
    intro P hP
    have hc : E.symm P ∈ C.chart.source := by
      simpa only [OpenPartialHomeomorph.symm_symm,Set.mem_preimage] using hP.2
    have he := E.right_inv hP.1
    rw [hEq] at he
    exact ⟨E.symm P,hc,he,rfl⟩
  have hrep : ∀ q ∈ C.chart.source,
      e (Preprint.squarePatchMap x side q) = C.chart q := by
    intro q _
    change C.chart (E.symm (Preprint.squarePatchMap x side q)) = C.chart q
    rw [hEleft q]
  have hinv : ∀ t ∈ e.target,
      e.symm t = Preprint.squarePatchMap x side (C.chart.symm t) := by
    intro t _
    change E.symm.symm (C.chart.symm t) = _
    rw [OpenPartialHomeomorph.symm_symm,hEq]
  refine ⟨⟨side,C,e,hlift,hrep,(fun _ h => h.1),hinv⟩,rfl,?_⟩
  have hm := E.map_source (show p ∈ E.source from Set.mem_univ p)
  rw [hEq] at hm
  exact ⟨hm,by simpa only [OpenPartialHomeomorph.symm_symm,Set.mem_preimage,hEleft p] using hp⟩

lemma square_curve_time_chart_at (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (P : Preprint.SquareCurve x) : ∃ C : SquareCurveTimeChart x, P ∈ C.chart.source := by
  obtain ⟨_,_,_,hEmb,_,hcover⟩ := Preprint.one_site_compactification x hx
  obtain ⟨side,p,hpP⟩ := hcover P
  obtain ⟨C,hp⟩ := square_time_chart_at x hx side p
  obtain ⟨D,hs,hpD⟩ := lift_square_time_chart x side C (hEmb side) p hp
  exact ⟨D,by rwa [hpP] at hpD⟩

end HarperSquare.ProveWalk
