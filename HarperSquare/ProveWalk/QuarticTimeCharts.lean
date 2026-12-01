import HarperSquare.ProveWalk.QuarticDerivatives
import HarperSquare.ProveWalk.ScalarTimeNeighborhoods

/-! Lemma 6.4(ii): actual local elapsed-time charts on
the explicit quartic. Their inverse coordinates solve the quartic
Hamiltonian equation; their differentials evaluate to one on its
velocity. These are the charts used in Proposition 6.5, Step 3. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

structure SquareTimeChart (x : ℝ) (side : Bool) where
  chart : OpenPartialHomeomorph (Preprint.SquarePatch x) ℂ
  time : TimePair → ℂ
  represents : ∀ q ∈ chart.source, chart q = time q.val
  analytic : ∀ q ∈ chart.source, AnalyticAt ℂ time q.val
  dual : ∀ q ∈ chart.source,
    fderiv ℂ time q.val (Preprint.squareVelocity x side q.val) = 1
  inverse_velocity : ∀ t ∈ chart.target,
    HasDerivAt (fun s : ℂ => (chart.symm s).val)
      (Preprint.squareVelocity x side (chart.symm t).val) t

lemma square_time_chart_nonbranch (x : ℝ) (p : Preprint.SquarePatch x)
    (hp : p.val.2 ≠ 0) : ∃ C : SquareTimeChart x true, p ∈ C.chart.source := by
  obtain ⟨g,G,hg0,hga,hpG,hGfst,hGinv⟩ := square_patch_graph_nonbranch x p hp
  let V : ℂ → ℂ := fun u => g u/2
  have hVa : AnalyticAt ℂ V p.val.1 := hga.div analyticAt_const (by norm_num)
  have hV0 : V p.val.1 ≠ 0 := by
    change g p.val.1/2 ≠ 0
    rw [hg0]
    exact div_ne_zero hp (by norm_num)
  obtain ⟨P,hpP,hP0,hPsource,hPinv⟩ := scalar_time_chart_neighborhood V p.val.1 hVa hV0
  let e := G.trans P
  let T : TimePair → ℂ := fun q => P q.1
  have hsource (q : Preprint.SquarePatch x) (hq : q ∈ e.source) :
      q ∈ G.source ∧ q.val.1 ∈ P.source := by
    exact ⟨hq.1,by simpa only [OpenPartialHomeomorph.symm_symm,Set.mem_preimage,hGfst q] using hq.2⟩
  have hgraph (q : Preprint.SquarePatch x) (hq : q ∈ G.source) : g q.val.1 = q.val.2 := by
    have he := hGinv (G q) (G.map_source hq)
    rw [G.left_inv hq,hGfst q] at he
    exact (congrArg Prod.snd he).symm
  have hlevel (u : ℂ) (hu : u ∈ G.target) : g u^2 = Preprint.squareQuartic x u := by
    have he := (G.symm u).property
    rw [hGinv u hu] at he
    exact he
  have hrep : ∀ q ∈ e.source, e q = T q.val := by
    intro q _
    change P (G q) = P q.val.1
    rw [hGfst q]
  have hTa : ∀ q ∈ e.source, AnalyticAt ℂ T q.val := by
    intro q hq
    exact (hPsource q.val.1 (hsource q hq).2).2.2.1.comp analyticAt_fst
  have hdual : ∀ q ∈ e.source,
      fderiv ℂ T q.val (Preprint.squareVelocity x true q.val) = 1 := by
    intro q hq
    have hq' := hsource q hq
    have hP := hPsource q.val.1 hq'.2
    have hD := hP.2.2.2.hasFDerivAt.comp q.val (hasFDerivAt_fst (𝕜 := ℂ) (p := q.val))
    change HasFDerivAt T _ q.val at hD
    rw [hD.fderiv]
    change (q.val.2/2)*(V q.val.1)⁻¹ = 1
    rw [← hgraph q hq'.1]
    exact mul_inv_cancel₀ hP.2.1
  have hInv : ∀ t ∈ e.target,
      HasDerivAt (fun s : ℂ => (e.symm s).val)
        (Preprint.squareVelocity x true (e.symm t).val) t := by
    intro t ht
    let u := P.symm t
    have huP : u ∈ P.source := P.map_target ht.1
    have huG : u ∈ G.target := ht.2
    have hVu := (hPsource u huP).1
    have hgu : AnalyticAt ℂ g u := by
      have hg2 : AnalyticAt ℂ (fun z => V z*(2:ℂ)) u := hVu.mul analyticAt_const
      convert hg2 using 1
      funext z
      dsimp [V]
      ring
    have hlocal : (fun z => g z^2) =ᶠ[𝓝 u] Preprint.squareQuartic x := by
      filter_upwards [G.open_target.mem_nhds huG] with z hz
      exact hlevel z hz
    have hγ : HasDerivAt P.symm (g u/2) t := hPinv t ht.1
    have hd := quartic_graph_reparam_velocity x g P.symm t 1 hgu hlocal (by simpa using hγ)
    have heq : (fun s : ℂ => (e.symm s).val) =ᶠ[𝓝 t]
        (fun s => (P.symm s,g (P.symm s))) := by
      filter_upwards [e.open_target.mem_nhds ht] with s hs
      exact hGinv (P.symm s) hs.2
    have hpoint : (e.symm t).val = (u,g u) := hGinv u huG
    rw [hpoint]
    simpa only [one_smul] using hd.congr_of_eventuallyEq heq
  refine ⟨⟨e,T,hrep,hTa,hdual,hInv⟩,?_⟩
  exact ⟨hpG,by simpa only [OpenPartialHomeomorph.symm_symm,Set.mem_preimage,hGfst p] using hpP⟩

end HarperSquare.ProveWalk
