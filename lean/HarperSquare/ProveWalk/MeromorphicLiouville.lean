import HarperSquare.ProveWalk.MeromorphicGermBridge
import Mathlib.Analysis.Complex.Liouville

/-! Proposition 7.3 Step 2: a nonconstant complete
meromorphic multiplier cannot stay bounded in the disk. Local bounds
exclude a pole, so the usual entire-function Liouville theorem applies. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma meromorphic_nf_analytic_of_bound (f : ℂ → ℂ) (x : ℂ) (hf : MeromorphicNFAt f x)
    (M : ℝ) (hM : ∀ᶠ t in 𝓝[≠] x, ‖f t‖ ≤ M) : AnalyticAt ℂ f x := by
  rcases meromorphicNFAt_iff_analyticAt_or.mp hf with ha | ⟨hm,ho,hzero⟩
  · exact ha
  · have ht : Tendsto (fun t => ‖f t‖) (𝓝[≠] x) atTop :=
      tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg ho)
    obtain ⟨t,hle,hgt⟩ := (hM.and (ht.eventually_gt_atTop M)).exists
    exact False.elim (not_lt_of_ge hle hgt)

lemma bounded_meromorphic_nf_constant (f : ℂ → ℂ) (hf : MeromorphicNFOn f univ)
    (M : ℝ) (hM : ∀ t, ‖f t‖ ≤ M) : ∃ c, ∀ t, f t = c := by
  have ha : Differentiable ℂ f := fun x =>
    (meromorphic_nf_analytic_of_bound f x (hf (mem_univ x)) M (Eventually.of_forall hM)).differentiableAt
  apply ha.exists_const_forall_eq_of_bounded
  exact isBounded_iff_forall_norm_le.mpr ⟨M,fun y hy => by
    obtain ⟨t,rfl⟩ := hy
    exact hM t⟩

lemma nonconstant_meromorphic_nf_has_outside (f : ℂ → ℂ) (hf : MeromorphicNFOn f univ)
    (hnon : ¬ ∃ c, ∀ t, f t = c) : ∃ t, 1 < ‖f t‖ := by
  by_contra h
  push_neg at h
  exact hnon (bounded_meromorphic_nf_constant f hf 1 h)

end HarperSquare.ProveWalk
