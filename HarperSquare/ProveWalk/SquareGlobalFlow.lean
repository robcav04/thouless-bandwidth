import HarperSquare.ProveWalk.SquareChartAgreement
import HarperSquare.ProveWalk.ProperTimeFlow
import HarperSquare.ProveWalk.SquareCurveNontrivial

/-! Lemma 6.4(ii) and Proposition 6.5, Step 3: the
actual quartic time charts agree on overlaps. Compactness supplies a
finite compatible subcover, to which Lemma 6.4(i) applies as stated.
The resulting global flow agrees with every actual local time chart. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.ProveWalk

structure SquareFlowModel (x : ℝ) where
  flow : Preprint.GlobalComplexFlow (Preprint.SquareCurve x)
  time_spec : ∀ C : SquareCurveTimeChart x, ∀ p ∈ C.chart.source,
    (fun t : ℂ => flow.act t p) =ᶠ[𝓝 (0:ℂ)] (fun t => C.chart.symm (C.chart p+t))

lemma square_global_flow (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) : Nonempty (SquareFlowModel x) := by
  classical
  obtain ⟨hCompact,hT2,hConn,_,_,_⟩ := Preprint.one_site_compactification x hx
  letI : CompactSpace (Preprint.SquareCurve x) := hCompact
  letI : T2Space (Preprint.SquareCurve x) := hT2
  letI : Nontrivial (Preprint.SquareCurve x) := squareCurve_nontrivial x
  choose γ hγ using (fun p : Preprint.SquareCurve x => square_curve_time_chart_at x hx p)
  choose F hFp hSub hSpec using (fun p : Preprint.SquareCurve x =>
    proper_scalar_time_flow_chart (γ p).chart p (hγ p))
  have hAgree : ∀ i j p, p ∈ (F i).source → p ∈ (F j).source →
      (fun t => (F i).localFlow t p) =ᶠ[𝓝 (0:ℂ)] (fun t => (F j).localFlow t p) := by
    intro i j p hi hj
    exact (hSpec i p hi).trans
      (((γ i).time_translation_agrees (γ j) p (hSub i hi) (hSub j hj)).trans (hSpec j p hj).symm)
  have hcover : univ ⊆ ⋃ p, (F p).source := by
    intro p _
    exact mem_iUnion.mpr ⟨p,hFp p⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun p => (F p).source)
    (fun p => (F p).source_open) hcover
  let n := Fintype.card ↥s
  let e : Fin n ≃ ↥s := (Fintype.equivFin ↥s).symm
  let charts : Fin n → Preprint.FlowChart (Preprint.SquareCurve x) := fun j => F (e j).val
  have hfinite : ∀ p, ∃ j, p ∈ (charts j).source := by
    intro p
    obtain ⟨q,hq,hp⟩ := mem_iUnion₂.mp (hs (mem_univ p))
    refine ⟨e.symm ⟨q,hq⟩,?_⟩
    simpa only [charts,Equiv.apply_symm_apply] using hp
  obtain ⟨Φ,hΦ⟩ := Preprint.global_complex_flow n charts hfinite
    (fun i j p hi hj => hAgree (e i).val (e j).val p hi hj)
  refine ⟨⟨Φ,?_⟩⟩
  intro C p hp
  obtain ⟨j,hj⟩ := hfinite p
  exact (hΦ j p hj).trans ((hSpec (e j).val p hj).trans
    ((γ (e j).val).time_translation_agrees C p (hSub (e j).val hj) hp))

end HarperSquare.ProveWalk
