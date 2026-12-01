import HarperSquare.ProveWalk.SquareTime
import HarperSquare.ProveWalk.AnalyticRoots

/-! Lemma 6.4(ii): a regular implicit graph is an actual
open coordinate chart on the level curve. This elementary restriction
of the implicit-function chart retains the concrete affine coordinates. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set
namespace HarperSquare.ProveWalk

def levelGraphHomeomorph (H : TimePair → ℂ) (p : TimePair) (g : ℂ → ℂ)
    (U : Set TimePair) (V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (hg : ContinuousOn g V)
    (hgraph : ∀ z ∈ V, (z,g z) ∈ U ∧ H (z,g z) = H p)
    (huniq : ∀ q ∈ U, H q = H p → g q.1 = q.2) :
    OpenPartialHomeomorph {q : TimePair | H q = H p} ℂ := by
  classical
  let inv : ℂ → {q : TimePair | H q = H p} := fun z =>
    if h : H (z,g z) = H p then ⟨(z,g z),h⟩ else ⟨p,rfl⟩
  have hinv : ∀ z ∈ V, (inv z).val = (z,g z) := by
    intro z hz
    simp [inv,(hgraph z hz).2]
  refine {
    toFun := fun q => q.val.1
    invFun := inv
    source := {q | q.val ∈ U ∧ q.val.1 ∈ V}
    target := V
    map_source' := fun _ h => h.2
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
    continuousOn_invFun := ?_
    open_source := (hU.preimage continuous_subtype_val).inter
      (hV.preimage (continuous_fst.comp continuous_subtype_val))
    open_target := hV }
  · intro z hz
    change (inv z).val ∈ U ∧ (inv z).val.1 ∈ V
    rw [hinv z hz]
    exact ⟨(hgraph z hz).1,hz⟩
  · intro q hq
    apply Subtype.ext
    rw [hinv q.val.1 hq.2]
    exact Prod.ext rfl (huniq q.val hq.1 q.property)
  · intro z hz
    change (inv z).val.1 = z
    rw [hinv z hz]
  · apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact (continuousOn_id.prodMk hg).congr (fun z hz => hinv z hz)

lemma analytic_level_graph (H : TimePair → ℂ) (p : TimePair) (d : ℂ)
    (ha : AnalyticAt ℂ H p) (hd : HasDerivAt (fun z : ℂ => H (p.1,z)) d p.2)
    (hd0 : d ≠ 0) :
    ∃ g : ℂ → ℂ, ∃ e : OpenPartialHomeomorph {q : TimePair | H q = H p} ℂ,
      g p.1 = p.2 ∧ AnalyticAt ℂ g p.1 ∧ (⟨p,rfl⟩ : {q | H q = H p}) ∈ e.source ∧
      (∀ q, e q = q.val.1) ∧
      ∀ z ∈ e.target, (e.symm z).val = (z,g z) := by
  let A : TimePair → ℂ := fun q => H q-H p
  obtain ⟨g,hg0,hga,hgroot,hguniq⟩ := analytic_simple_root_complex A p.1 p.2 d
    (ha.sub analyticAt_const) (by simp [A]) (hd.sub_const (H p)) hd0
  have huniq : ∀ᶠ q in 𝓝 p, H q = H p ↔ g q.1 = q.2 := by
    simpa only [A,sub_eq_zero] using hguniq
  obtain ⟨U,hUsub,hU,hpU⟩ := mem_nhds_iff.mp huniq
  have hgraphCont : ContinuousAt (fun z : ℂ => (z,g z)) p.1 :=
    continuousAt_id.prodMk hga.continuousAt
  have hpgraph : (p.1,g p.1) = p := Prod.ext rfl hg0
  have hgraphT : Filter.Tendsto (fun z : ℂ => (z,g z)) (𝓝 p.1) (𝓝 p) := by
    have ht := hgraphCont.tendsto
    rwa [hpgraph] at ht
  have hgraphU : ∀ᶠ z in 𝓝 p.1, (z,g z) ∈ U :=
    hgraphT.eventually (show ∀ᶠ q in 𝓝 p, q ∈ U from hU.mem_nhds hpU)
  have hroot : ∀ᶠ z in 𝓝 p.1, H (z,g z) = H p := by
    simpa only [A,sub_eq_zero] using hgroot
  obtain ⟨V,hVsub,hV,hpV⟩ := mem_nhds_iff.mp
    (hgraphU.and (hroot.and hga.eventually_analyticAt))
  have hgV : ContinuousOn g V := fun z hz =>
    (hVsub hz).2.2.continuousAt.continuousWithinAt
  let e := levelGraphHomeomorph H p g U V hU hV hgV
    (fun z hz => ⟨(hVsub hz).1,(hVsub hz).2.1⟩)
    (fun q hq he => (hUsub hq).mp he)
  refine ⟨g,e,hg0,hga,⟨hpU,hpV⟩,(fun _ => rfl),?_⟩
  intro z hz
  change (if h : H (z,g z) = H p then (⟨(z,g z),h⟩ : {q | H q = H p}) else ⟨p,rfl⟩).val = _
  simp only [dif_pos (hVsub hz).2.1]

end HarperSquare.ProveWalk
