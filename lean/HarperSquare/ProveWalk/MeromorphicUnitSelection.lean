import HarperSquare.ProveWalk.CompleteOrbitUniqueness
import Mathlib.Analysis.Complex.OpenMapping

/-! Proposition 7.3 Step 2: take the unit-circle hit in
an affine torus chart. The local open-mapping fact lets us avoid the
discrete exceptional time itself and both momentum-stop multipliers. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma meromorphic_nf_eq_of_germ_at (f g : ℂ → ℂ) (hf : MeromorphicNFOn f univ)
    (hg : MeromorphicNFOn g univ) (x : ℂ) (hx : f =ᶠ[𝓝[≠] x] g) : f = g := by
  have hsub : MeromorphicOn (f-g) univ := hf.meromorphicOn.sub hg.meromorphicOn
  have ho : meromorphicOrderAt (f-g) x = ⊤ := meromorphicOrderAt_eq_top_iff.mpr
    (hx.mono (fun _ h => sub_eq_zero.mpr h))
  funext s
  have hs := hsub.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ x) (mem_univ s) ho
  have he : f =ᶠ[𝓝[≠] s] g := (meromorphicOrderAt_eq_top_iff.mp hs).mono (fun _ h => sub_eq_zero.mp h)
  exact (((hf (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg (mem_univ s))).mp he).eq_of_nhds

lemma meromorphic_nf_nonconstant_open (f : ℂ → ℂ) (hf : MeromorphicNFOn f univ)
    (hnon : ¬ ∃ c, ∀ t, f t = c) (x : ℂ) (ha : AnalyticAt ℂ f x) :
    𝓝 (f x) ≤ Filter.map f (𝓝 x) := by
  rcases ha.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · have he := meromorphic_nf_eq_of_germ_at f (fun _ => f x) hf
      (fun {_} _ => analyticAt_const.meromorphicNFAt) x (hconst.filter_mono nhdsWithin_le_nhds)
    exact False.elim (hnon ⟨f x,fun t => congrFun he t⟩)
  · exact hopen

lemma meromorphic_nf_analytic_of_ne_zero (f : ℂ → ℂ) (x : ℂ)
    (hf : MeromorphicNFAt f x) (hx : f x ≠ 0) : AnalyticAt ℂ f x := by
  apply hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  exact le_of_eq ((hf.meromorphicOrderAt_eq_zero_iff.mpr hx).symm)

lemma unit_circle_near_avoid (w : ℂ) (hw : ‖w‖ = 1) (U : Set ℂ) (hU : U ∈ 𝓝 w) :
    ∃ z ∈ U, ‖z‖ = 1 ∧ z ≠ w ∧ z ≠ 1 ∧ z ≠ -1 := by
  let φ : ℝ → ℂ := fun s => w*phase s
  have hφ : HasDerivAt φ (w*Complex.I) 0 := by
    simpa [φ,phase] using! (RowProofs.phase_hasDerivAt 0).const_mul w
  have hw0 : w ≠ 0 := by intro hz; rw [hz,norm_zero] at hw; norm_num at hw
  have hd : w*Complex.I ≠ 0 := mul_ne_zero hw0 Complex.I_ne_zero
  have ht : Tendsto φ (𝓝 (0:ℝ)) (𝓝 w) := by
    simpa [φ,phase] using hφ.continuousAt.tendsto
  have hUV : ∀ᶠ s in 𝓝[≠] (0:ℝ), φ s ∈ U := (ht.eventually hU).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hsU,hsw,hs1,hsm⟩ :=
    (hUV.and ((hφ.eventually_ne (c := w) hd).and ((hφ.eventually_ne (c := 1) hd).and (hφ.eventually_ne (c := -1) hd)))).exists
  refine ⟨φ s,hsU,?_,hsw,hs1,hsm⟩
  simp [φ,norm_mul,hw,phase,Complex.norm_exp]

lemma complete_orbit_regular_unit_point {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (hhit : ∃ t : ℂ, ‖Γ.w t‖ = 1) :
    ∃ s : ℂ, ‖Γ.w s‖ = 1 ∧ Γ.w s ≠ 1 ∧ Γ.w s ≠ -1 ∧
      Γ.u s ≠ 0 ∧ Γ.z s ≠ 0 ∧ Γ.u s ≠ -Complex.I ∧
      AnalyticAt ℂ Γ.u s ∧ AnalyticAt ℂ Γ.z s := by
  obtain ⟨t,ht⟩ := hhit
  have hwt : Γ.w t ≠ 0 := by intro hz; rw [hz,norm_zero] at ht; norm_num at ht
  have ha := meromorphic_nf_analytic_of_ne_zero Γ.w t (Γ.w_meromorphic (mem_univ t)) hwt
  have hmap := meromorphic_nf_nonconstant_open Γ.w Γ.w_meromorphic Γ.nonconstant t ha
  let Good : ℂ → Prop := fun s => Γ.u s ≠ 0 ∧ Γ.z s ≠ 0 ∧ Γ.u s ≠ -Complex.I ∧
    AnalyticAt ℂ Γ.u s ∧ AnalyticAt ℂ Γ.z s
  let U : Set ℂ := {s | s ≠ t → Good s}
  have hU : U ∈ 𝓝 t := by
    change ∀ᶠ s in 𝓝 t, s ≠ t → Good s
    simpa only [Good,mem_compl_iff,mem_singleton_iff] using
      eventually_nhdsWithin_iff.mp (Γ.torus_dense t)
  have hImage : Γ.w '' U ∈ 𝓝 (Γ.w t) := hmap (Filter.image_mem_map hU)
  obtain ⟨w,hwImage,hw1,hwt',hwpos,hwneg⟩ := unit_circle_near_avoid (Γ.w t) ht _ hImage
  obtain ⟨s,hsU,hsw⟩ := hwImage
  have hst : s ≠ t := by
    intro he
    exact hwt' (hsw.symm.trans (congrArg Γ.w he))
  refine ⟨s,?_,?_,?_,hsU hst⟩
  · rwa [hsw]
  · rwa [hsw]
  · rwa [hsw]

end HarperSquare.ProveWalk


