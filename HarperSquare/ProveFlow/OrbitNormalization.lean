import HarperSquare.ProveFlow.Sphere
import HarperSquare.ProveFlow.MeromorphicOrbit
import Mathlib.Analysis.Meromorphic.NormalForm

/-! Proposition 7.2, Step 3: meromorphic continuation
identifies coordinate germs and fixes their values at removable points. -/
noncomputable section
open Set Filter
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

/-- An analytic nonzero affine value identifies its projective limit, even
when the raw affine observable has been totalized to zero at infinity. -/
theorem sphere_lift_at_nonzero (φ : ℂ → OnePoint ℂ) (F : ℂ → ℂ) (s : ℂ)
    (hφ : ContinuousAt φ s) (hF : ContinuousAt F s) (hF0 : F s ≠ 0)
    (he : F =ᶠ[𝓝[≠] s] (fun t => sphereValue (φ t))) : φ s = (F s : OnePoint ℂ) := by
  have hne : ∀ᶠ t in 𝓝[≠] s, F t ≠ 0 := (hF.eventually_ne hF0).filter_mono nhdsWithin_le_nhds
  have heq : φ =ᶠ[𝓝[≠] s] (fun t => (F t : OnePoint ℂ)) := by
    filter_upwards [he,hne] with t ht hn
    have hfin : φ t ≠ ∞ := by
      intro h
      rw [h,sphereValue_infty] at ht
      exact hn ht
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hfin
    rw [← hz,sphereValue_coe] at ht
    rw [← hz]
    exact congrArg (fun z : ℂ => (z : OnePoint ℂ)) ht.symm
  have hc : ContinuousAt (fun t => (F t : OnePoint ℂ)) s :=
    OnePoint.isOpenEmbedding_coe.continuous.continuousAt.comp hF
  exact tendsto_nhds_unique ((hφ.tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
    (hc.tendsto.mono_left nhdsWithin_le_nhds)

/-- Identity propagation in the meromorphic coordinate of the compact orbit. -/
theorem meromorphic_germ_propagation (a b : ℂ → ℂ) (U : Set ℂ) (hU : IsPreconnected U)
    (ha : MeromorphicOn a U) (hb : MeromorphicOn b U) (s t : ℂ)
    (hs : s ∈ U) (ht : t ∈ U) (he : a =ᶠ[𝓝[≠] s] b) :
    a =ᶠ[𝓝[≠] t] b := by
  have hm : MeromorphicOn (fun z => a z-b z) U := ha.fun_sub hb
  have hz : meromorphicOrderAt (fun z => a z-b z) s = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [he] with z hz
    exact sub_eq_zero.mpr hz
  have hz' := hm.meromorphicOrderAt_eq_top_of_isPreconnected hU hs ht hz
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz'] with z hz
  exact sub_eq_zero.mp hz

/-- A coordinate that is nonzero on one germ is nonzero off isolated times
on every germ of the connected elapsed-time plane. -/
theorem meromorphic_global_eventually_ne (a : ℂ → ℂ) (ha : MeromorphicOn a univ)
    (c : ℂ) (h0 : ¬ a =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => c)) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, a t ≠ c := by
  have hm : MeromorphicAt (fun t => a t-c) s := (ha s (mem_univ s)).fun_sub (MeromorphicAt.const c s)
  rcases hm.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    apply h0
    apply meromorphic_germ_propagation a (fun _ => c) univ isPreconnected_univ ha
      (fun t _ => MeromorphicAt.const c t) s 0 (mem_univ s) (mem_univ 0)
    filter_upwards [hzero] with t ht
    exact sub_eq_zero.mp ht
  · exact hne.mono fun t ht h => ht (sub_eq_zero.mpr h)

/-- The normalized quotient gives the multiplier at every regular affine
point; its value at a pole is fixed by meromorphic continuation. -/
theorem normalized_quotient_value (u : ℂ → ℂ) (hu : MeromorphicOn u univ)
    (s : ℂ) (hs : AnalyticAt ℂ u s) (hne : u s ≠ -Complex.I) :
    toMeromorphicNFOn (fun t => (u t-Complex.I)/(u t+Complex.I)) univ s =
      (u s-Complex.I)/(u s+Complex.I) := by
  let v : ℂ → ℂ := fun t => (u t-Complex.I)/(u t+Complex.I)
  have hm : MeromorphicOn v univ := fun t ht =>
    ((hu t ht).fun_sub (MeromorphicAt.const _ t)).fun_div
      ((hu t ht).fun_add (MeromorphicAt.const _ t))
  have hv : AnalyticAt ℂ v s := (hs.sub analyticAt_const).div (hs.add analyticAt_const)
    (by intro h; exact hne (eq_neg_of_add_eq_zero_left h))
  have he := (meromorphicNFOn_toMeromorphicNFOn v univ (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    hv.meromorphicNFAt
  exact (he.mp (hm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s))).eq_of_nhds

end HarperSquare.ProveFlow
