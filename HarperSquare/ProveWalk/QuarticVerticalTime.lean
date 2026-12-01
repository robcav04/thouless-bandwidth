import HarperSquare.ProveWalk.QuarticBranchGraph
import HarperSquare.ProveWalk.QuarticTimeCharts
import HarperSquare.ProveWalk.ChartNeighborhoods

/-! Lemma 6.4(ii): the elapsed-time chart at a branch
point uses R as parameter, with du solved analytically. Its dual
time form remains holomorphic where the expression 2du/R is singular. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma square_time_chart_vertical (x : ℝ) (p : Preprint.SquarePatch x)
    (hp : p.val.1*(1+p.val.1^2)-2*(x:ℂ)^2*p.val.1 ≠ 0) :
    ∃ C : SquareTimeChart x true, p ∈ C.chart.source := by
  obtain ⟨g,G₀,hg0,hga,hpG₀,hG₀snd,hG₀inv⟩ := square_patch_graph_vertical x p hp
  have hgaG : AnalyticAt ℂ g (G₀ p) := by rwa [hG₀snd p]
  obtain ⟨G,hpG,hGe,hGsub,hGie,hGtarg,hgAll⟩ := shrink_chart_for_analytic G₀ p hpG₀ g hgaG
  have hGsnd : ∀ q, G q = q.val.2 := fun q => (hGe q).trans (hG₀snd q)
  have hGinv : ∀ z ∈ G.target, (G.symm z).val = (g z,z) := by
    intro z hz
    rw [hGie z]
    exact hG₀inv z (hGtarg hz)
  let V : ℂ → ℂ := fun u => g u*(1+(g u)^2)-2*(x:ℂ)^2*g u
  have hVa : AnalyticAt ℂ V p.val.2 :=
    (hga.mul (analyticAt_const.add (hga.pow 2))).sub (analyticAt_const.mul hga)
  have hV0 : V p.val.2 ≠ 0 := by simpa only [V,hg0] using hp
  obtain ⟨P,hpP,hP0,hPsource,hPinv⟩ := scalar_time_chart_neighborhood V p.val.2 hVa hV0
  let e := G.trans P
  let T : TimePair → ℂ := fun q => P q.2
  have hsource (q : Preprint.SquarePatch x) (hq : q ∈ e.source) :
      q ∈ G.source ∧ q.val.2 ∈ P.source := by
    exact ⟨hq.1,by simpa only [OpenPartialHomeomorph.symm_symm,Set.mem_preimage,hGsnd q] using hq.2⟩
  have hgraph (q : Preprint.SquarePatch x) (hq : q ∈ G.source) : g q.val.2 = q.val.1 := by
    have he := hGinv (G q) (G.map_source hq)
    rw [G.left_inv hq,hGsnd q] at he
    exact (congrArg Prod.fst he).symm
  have hlevel (u : ℂ) (hu : u ∈ G.target) : u^2 = Preprint.squareQuartic x (g u) := by
    have he := (G.symm u).property
    rw [hGinv u hu] at he
    exact he
  have hrep : ∀ q ∈ e.source, e q = T q.val := by
    intro q _
    change P (G q) = P q.val.2
    rw [hGsnd q]
  have hTa : ∀ q ∈ e.source, AnalyticAt ℂ T q.val := by
    intro q hq
    exact (hPsource q.val.2 (hsource q hq).2).2.2.1.comp analyticAt_snd
  have hdual : ∀ q ∈ e.source,
      fderiv ℂ T q.val (Preprint.squareVelocity x true q.val) = 1 := by
    intro q hq
    have hq' := hsource q hq
    have hP := hPsource q.val.2 hq'.2
    have hD := hP.2.2.2.hasFDerivAt.comp q.val (hasFDerivAt_snd (𝕜 := ℂ) (p := q.val))
    change HasFDerivAt T _ q.val at hD
    rw [hD.fderiv]
    change (q.val.1*(1+q.val.1^2)-2*(x:ℂ)^2*q.val.1)*(V q.val.2)⁻¹ = 1
    rw [← hgraph q hq'.1]
    exact mul_inv_cancel₀ hP.2.1
  have hInv : ∀ t ∈ e.target,
      HasDerivAt (fun s : ℂ => (e.symm s).val)
        (Preprint.squareVelocity x true (e.symm t).val) t := by
    intro t ht
    let u := P.symm t
    have huG : u ∈ G.target := ht.2
    have hlocal : (fun z : ℂ => z^2) =ᶠ[𝓝 u] (fun z => Preprint.squareQuartic x (g z)) := by
      filter_upwards [G.open_target.mem_nhds huG] with z hz
      exact hlevel z hz
    have hγ : HasDerivAt P.symm (V u) t := hPinv t ht.1
    have hd := quartic_vertical_reparam_velocity x g P.symm t 1 (hgAll u huG) hlocal
      (by simpa only [one_mul] using hγ)
    have heq : (fun s : ℂ => (e.symm s).val) =ᶠ[𝓝 t]
        (fun s => (g (P.symm s),P.symm s)) := by
      filter_upwards [e.open_target.mem_nhds ht] with s hs
      exact hGinv (P.symm s) hs.2
    have hpoint : (e.symm t).val = (g u,u) := hGinv u huG
    rw [hpoint]
    simpa only [one_smul] using hd.congr_of_eventuallyEq heq
  refine ⟨⟨e,T,hrep,hTa,hdual,hInv⟩,?_⟩
  exact ⟨hpG,by simpa only [OpenPartialHomeomorph.symm_symm,Set.mem_preimage,hGsnd p] using hpP⟩

end HarperSquare.ProveWalk
