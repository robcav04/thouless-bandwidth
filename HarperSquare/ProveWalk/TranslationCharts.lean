import HarperSquare.PreprintFlow
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Lemma 6.4(i): a local time coordinate gives a compatible
holomorphic flow chart. In time coordinates the flow is translation.
The value outside the chart is chosen outside its source, so the
continuity requirement only tests actual local translations. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set Metric
namespace HarperSquare.ProveWalk

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

def chartTranslation (e : OpenPartialHomeomorph X (Fin n → ℂ)) (outside : X)
    (v : Fin n → ℂ) (t : ℂ) (p : X) : X := by
  classical
  exact if p ∈ e.source ∧ e p+t • v ∈ e.target then e.symm (e p+t • v) else outside

lemma chartTranslation_of_mem (e : OpenPartialHomeomorph X (Fin n → ℂ)) (outside : X)
    (v : Fin n → ℂ) (t : ℂ) (p : X)
    (hp : p ∈ e.source) (ht : e p+t • v ∈ e.target) :
    chartTranslation e outside v t p = e.symm (e p+t • v) := by
  simp [chartTranslation,hp,ht]

lemma chartTranslation_continuousAt (e : OpenPartialHomeomorph X (Fin n → ℂ))
    (outside : X) (v : Fin n → ℂ) (t : ℂ) (p : X)
    (hp : p ∈ e.source) (ht : e p+t • v ∈ e.target) :
    ContinuousAt (fun a : ℂ × X => chartTranslation e outside v a.1 a.2) (t,p) := by
  have he : ContinuousAt e p := e.continuousOn.continuousAt (e.open_source.mem_nhds hp)
  have hT : ContinuousAt (fun a : ℂ × X => e a.2+a.1 • v) (t,p) :=
    (he.comp continuous_snd.continuousAt).add (continuous_fst.continuousAt.smul continuousAt_const)
  have hI : ContinuousAt e.symm (e p+t • v) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds ht)
  have hc : ContinuousAt (fun a : ℂ × X => e.symm (e a.2+a.1 • v)) (t,p) :=
    ContinuousAt.comp (f := fun a : ℂ × X => e a.2+a.1 • v)
      (g := e.symm) (x := (t,p)) hI hT
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp),
    hT.preimage_mem_nhds (e.open_target.mem_nhds ht)] with a ha hat
  exact chartTranslation_of_mem e outside v a.1 a.2 ha hat

def translationFlowChart (e : OpenPartialHomeomorph X (Fin n → ℂ)) (outside : X)
    (houtside : outside ∉ e.source) (v : Fin n → ℂ) : Preprint.FlowChart X where
  dim := n
  source := e.source
  source_open := e.open_source
  coord := e
  embedding := e.isEmbedding_restrict
  ambient := univ
  ambient_open := isOpen_univ
  image := subset_univ _
  field := fun _ => v
  holomorphic := fun _ _ => analyticAt_const
  localFlow := chartTranslation e outside v
  local_spec := by
    intro p hp
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hp))
    let ε := r/(‖v‖+1)
    have hden : 0 < ‖v‖+1 := by positivity
    have hε : 0 < ε := div_pos hr hden
    have hεeq : ε*(‖v‖+1) = r := div_mul_cancel₀ r hden.ne'
    have htarget : ∀ t : ℂ, ‖t‖ < ε → e p+t • v ∈ e.target := by
      intro t ht
      apply hball
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
      nlinarith [norm_nonneg t,norm_nonneg v]
    have hsource : ∀ t : ℂ, ‖t‖ < ε → chartTranslation e outside v t p ∈ e.source := by
      intro t ht
      rw [chartTranslation_of_mem e outside v t p hp (htarget t ht)]
      exact e.map_target (htarget t ht)
    have hcoord : ∀ t : ℂ, ‖t‖ < ε →
        e (chartTranslation e outside v t p) = e p+t • v := by
      intro t ht
      rw [chartTranslation_of_mem e outside v t p hp (htarget t ht)]
      exact e.right_inv (htarget t ht)
    refine ⟨ε,hε,hsource,?_,?_,?_⟩
    · rw [chartTranslation_of_mem e outside v 0 p hp (htarget 0 (by simpa using hε))]
      simpa using e.left_inv hp
    · intro t ht
      have hd : HasDerivAt (fun s : ℂ => e p+s • v) v t := by
        simpa only [Pi.add_apply,zero_add,one_smul] using!
          (hasDerivAt_const t (e p)).add ((hasDerivAt_id t).smul_const v)
      apply hd.congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const ht] with s hs
      exact hcoord s hs
    · intro s t hst
      have ht : ‖t‖ < ε := by linarith [norm_nonneg s]
      have hsum : ‖s+t‖ < ε := (norm_add_le s t).trans_lt hst
      have he : e (chartTranslation e outside v t p)+s • v = e p+(s+t) • v := by
        rw [hcoord t ht,add_smul]
        abel
      rw [chartTranslation_of_mem e outside v (s+t) p hp (htarget _ hsum),
        chartTranslation_of_mem e outside v s _ (hsource t ht)
          (by rw [he]; exact htarget _ hsum),he]
  continuous := by
    intro a ha
    have hp := ha.1
    obtain ⟨ε,hε,ht,hpres⟩ := ha.2
    have hlocal := hpres a.1 ht
    have htarget : e a.2+a.1 • v ∈ e.target := by
      by_contra he
      have hf : chartTranslation e outside v a.1 a.2 = outside := by
        simp only [chartTranslation,if_neg (not_and.mpr (fun _ => he))]
      exact houtside (hf ▸ hlocal)
    exact (chartTranslation_continuousAt e outside v a.1 a.2 hp htarget).continuousWithinAt

end HarperSquare.ProveWalk
