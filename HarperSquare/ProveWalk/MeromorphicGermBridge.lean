import HarperSquare.PreprintFlow
import Mathlib.Analysis.Meromorphic.Order

/-! Lemma 6.4(ii), used in Proposition 6.5 Step 3:
meromorphic continuation identifies the complete one-site coordinate
germs with the actual compact-quartic trajectory and transfers returns. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma meromorphic_germ_global (f g : ℂ → ℂ) (hf : MeromorphicOn f univ)
    (hg : MeromorphicOn g univ) (h0 : f =ᶠ[𝓝[≠] (0:ℂ)] g) :
    ∀ s : ℂ, f =ᶠ[𝓝[≠] s] g := by
  have hsub : MeromorphicOn (f-g) univ := hf.sub hg
  have ho : meromorphicOrderAt (f-g) 0 = ⊤ := meromorphicOrderAt_eq_top_iff.mpr
    (h0.mono (fun _ h => sub_eq_zero.mpr h))
  intro s
  have hs := hsub.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ 0) (mem_univ s) ho
  exact (meromorphicOrderAt_eq_top_iff.mp hs).mono (fun _ h => sub_eq_zero.mp h)

lemma meromorphic_transfer_period (f g : ℂ → ℂ) (hf : MeromorphicOn f univ)
    (hg : MeromorphicOn g univ) (h0 : f =ᶠ[𝓝[≠] (0:ℂ)] g)
    (T : ℂ) (hper : ∀ t, g (t+T) = g t) :
    (fun t => f (t+T)) =ᶠ[𝓝[≠] (0:ℂ)] f := by
  have hall := meromorphic_germ_global f g hf hg h0
  have hshift : Tendsto (fun t : ℂ => t+T) (𝓝[≠] (0:ℂ)) (𝓝[≠] T) := by
    simpa only [id_eq,zero_add] using ((hasDerivAt_id (0:ℂ)).add_const T).tendsto_nhdsNE (by norm_num)
  filter_upwards [(hall T).comp_tendsto hshift,hall 0] with t ht hzero
  exact ht.trans ((hper t).trans hzero.symm)

lemma complete_orbit_physical_zero {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0)
    (hmatch : Γ.u =ᶠ[𝓝[≠] (0:ℂ)] u) :
    AnalyticAt ℂ Γ.w 0 ∧ ‖Γ.w 0‖ = 1 := by
  have heq : Γ.u =ᶠ[𝓝 (0:ℂ)] u :=
    ((Γ.u_meromorphic (mem_univ (0:ℂ))).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hu.meromorphicNFAt).mp hmatch
  have hau : AnalyticAt ℂ Γ.u 0 := hu.congr heq.symm
  have hΓu0 : Γ.u 0 = 0 := heq.eq_of_nhds.trans hu0
  have hden : Γ.u 0+Complex.I ≠ 0 := by rw [hΓu0,zero_add]; exact Complex.I_ne_zero
  have haw : AnalyticAt ℂ (fun t => layerMultiplier (Γ.u t)) 0 :=
    (hau.sub analyticAt_const).div (hau.add analyticAt_const) hden
  have hne : ∀ᶠ t in 𝓝 (0:ℂ), Γ.u t ≠ -Complex.I :=
    hau.continuousAt.eventually_ne (by rw [hΓu0]; exact neg_ne_zero.mpr Complex.I_ne_zero |>.symm)
  have hw : Γ.w =ᶠ[𝓝 (0:ℂ)] (fun t => layerMultiplier (Γ.u t)) := by
    filter_upwards [hau.eventually_analyticAt,hne] with t ht hti
    exact Γ.multiplier t ht hti
  refine ⟨haw.congr hw.symm,?_⟩
  rw [hw.eq_of_nhds,hΓu0]
  simp [layerMultiplier]

end HarperSquare.ProveWalk

