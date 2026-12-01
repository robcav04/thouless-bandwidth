import HarperSquare.ProveWalk.OddFixedExistence
import HarperSquare.ProveWalk.EvenFixedExistence
import HarperSquare.ProveWalk.FixedGermReadouts

/-! Proposition 7.3 Steps 1 and 3: existence at both
parities, and the final even-sign comparison with the sign-selected
fixed orbit constructed in Step 1. Other fixed orbits have the same
stopped-height difference. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma complete_fixed_multiplier_value {f : Flux} {x : ℝ} (germ : Preprint.LevelGerm f x)
    (hg : Preprint.FixedGerm germ) (hua : AnalyticAt ℂ germ.u 0)
    (Γ : Preprint.CompleteLevelOrbit f x)
    (hΓu : Γ.u =ᶠ[𝓝[≠] (0:ℂ)] germ.u) (hΓz : Γ.z =ᶠ[𝓝[≠] (0:ℂ)] germ.z) :
    Γ.w 0 = layerMultiplier (germ.u 0) := by
  have hstart := complete_fixed_initial germ hg Γ hΓu hΓz
  have he : Γ.u =ᶠ[𝓝 (0:ℂ)] germ.u :=
    ((Γ.u_meromorphic (mem_univ 0)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hua.meromorphicNFAt).mp hΓu
  rw [Γ.multiplier 0 hstart.1 hstart.2.2.1,he.eq_of_nhds]

lemma reflection_germ_existence_sign (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (C : PhysicalCircuitData f x) :
    (∃ germ : Preprint.LevelGerm f x, Preprint.FixedGerm germ) ∧
      (Even f.q → realSign (g f x-g f (-x)) = realSign (chi f*x)) := by
  rcases Nat.even_or_odd f.q with hq | hq
  · obtain ⟨germ,hg,hua,hsign⟩ := even_fixed_germ_exists_sign f x hq hx
    obtain ⟨Γ,hΓu,hΓz,hR⟩ := fixed_germ_has_readouts f x hx C germ hg
    refine ⟨⟨germ,hg⟩,?_⟩
    intro hEven
    have hreadout : realSign (Γ.w 0).re = realSign (g f x-g f (-x)) := by
      simpa only [Complex.ofReal_zero] using hR.sign_readout hq (0:ℝ)
    have hvalue := complete_fixed_multiplier_value germ hg hua Γ hΓu hΓz
    exact hreadout.symm.trans (by rw [hvalue]; exact hsign)
  · refine ⟨odd_fixed_germ_exists f x hq hx,?_⟩
    intro hEven
    obtain ⟨a,ha⟩ := hEven
    obtain ⟨b,hb⟩ := hq
    omega

end HarperSquare.ProveWalk
