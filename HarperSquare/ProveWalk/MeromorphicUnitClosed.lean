import HarperSquare.ProveWalk.MeromorphicUnitSelection
import Mathlib.Topology.Sequences

/-! Proposition 7.3 Step 2: the physical unit locus is
closed even when the multiplier is represented in meromorphic normal
form. Its running affine points are dense in that locus. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma meromorphic_nf_unit_closed (w : ℂ → ℂ) (hw : MeromorphicNFOn w univ) :
    IsClosed {t | ‖w t‖ = 1} := by
  apply isSeqClosed_iff_isClosed.mp
  intro a z ha hlim
  rcases meromorphicNFAt_iff_analyticAt_or.mp (hw (mem_univ z)) with hza | ⟨hzm,hzo,hz0⟩
  · have hv : (fun n => ‖w (a n)‖) = (fun _ => (1:ℝ)) := funext ha
    have hl := hza.continuousAt.norm.tendsto.comp hlim
    change Tendsto (fun n => ‖w (a n)‖) atTop (𝓝 ‖w z‖) at hl
    rw [hv] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  · have hne : ∀ n, a n ≠ z := by
      intro n hn
      have h := ha n
      change ‖w (a n)‖ = 1 at h
      rw [hn,hz0,norm_zero] at h
      norm_num at h
    have hseq : Tendsto a atTop (𝓝[≠] z) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hne⟩
    have hpole : Tendsto (fun t => ‖w t‖) (𝓝[≠] z) atTop :=
      tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hzo)
    obtain ⟨n,hn⟩ := ((hpole.comp hseq).eventually_gt_atTop 1).exists
    exact False.elim (not_lt_of_ge (le_of_eq (ha n)) hn)

def RegularUnitTime {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x) (s : ℂ) : Prop :=
  ‖Γ.w s‖ = 1 ∧ Γ.w s ≠ 1 ∧ Γ.w s ≠ -1 ∧
    Γ.u s ≠ 0 ∧ Γ.z s ≠ 0 ∧ Γ.u s ≠ -Complex.I ∧
    AnalyticAt ℂ Γ.u s ∧ AnalyticAt ℂ Γ.z s

lemma regular_unit_time_near {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (t : ℂ) (ht : ‖Γ.w t‖ = 1) (V : Set ℂ) (hV : V ∈ 𝓝 t) :
    ∃ s ∈ V, RegularUnitTime Γ s := by
  have hwt : Γ.w t ≠ 0 := by intro hz; rw [hz,norm_zero] at ht; norm_num at ht
  have ha := meromorphic_nf_analytic_of_ne_zero Γ.w t (Γ.w_meromorphic (mem_univ t)) hwt
  have hmap := meromorphic_nf_nonconstant_open Γ.w Γ.w_meromorphic Γ.nonconstant t ha
  let Good : ℂ → Prop := fun s => Γ.u s ≠ 0 ∧ Γ.z s ≠ 0 ∧ Γ.u s ≠ -Complex.I ∧
    AnalyticAt ℂ Γ.u s ∧ AnalyticAt ℂ Γ.z s
  let U : Set ℂ := V ∩ {s | s ≠ t → Good s}
  have hU : U ∈ 𝓝 t := by
    apply inter_mem hV
    change ∀ᶠ s in 𝓝 t, s ≠ t → Good s
    simpa only [Good,mem_compl_iff,mem_singleton_iff] using
      eventually_nhdsWithin_iff.mp (Γ.torus_dense t)
  have hImage : Γ.w '' U ∈ 𝓝 (Γ.w t) := hmap (Filter.image_mem_map hU)
  obtain ⟨w,hwImage,hw1,hwt',hwpos,hwneg⟩ := unit_circle_near_avoid (Γ.w t) ht _ hImage
  obtain ⟨s,hsU,hsw⟩ := hwImage
  have hst : s ≠ t := by
    intro he
    exact hwt' (hsw.symm.trans (congrArg Γ.w he))
  refine ⟨s,hsU.1,?_,?_,?_,hsU.2 hst⟩
  · rwa [hsw]
  · rwa [hsw]
  · rwa [hsw]

lemma unit_time_mem_closure_regular {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (t : ℂ) (ht : ‖Γ.w t‖ = 1) : t ∈ closure {s | RegularUnitTime Γ s} := by
  apply mem_closure_iff_nhds.mpr
  intro V hV
  obtain ⟨s,hsV,hs⟩ := regular_unit_time_near Γ t ht V hV
  exact ⟨s,hsV,hs⟩

end HarperSquare.ProveWalk
