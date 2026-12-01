import HarperSquare.ProveWalk.LogarithmicArea

/-! Remark 6.3: a continuous gain with
values ±1 is locally constant; differentiating it gives zero individual
node area. The matrix gain classification is supplied by phase_free_nodes. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.MeanSteps

lemma sign_gain_locally_constant (G : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (hG : ContinuousAt G p) (hsign : ∀ᶠ s in 𝓝 p, G s = 1 ∨ G s = -1) :
    G =ᶠ[𝓝 p] (fun _ => G p) := by
  rcases hsign.self_of_nhds with hpos | hneg
  · have hsep : G p ≠ -1 := by rw [hpos]; norm_num
    filter_upwards [hsign,hG.eventually_ne hsep] with s hs hne
    rcases hs with hs | hs
    · exact hs.trans hpos.symm
    · exact False.elim (hne hs)
  · have hsep : G p ≠ 1 := by rw [hneg]; norm_num
    filter_upwards [hsign,hG.eventually_ne hsep] with s hs hne
    rcases hs with hs | hs
    · exact False.elim (hne hs)
    · exact hs.trans hneg.symm

lemma sign_gain_derivative_zero (G : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (hG : ContinuousAt G p) (hsign : ∀ᶠ s in 𝓝 p, G s = 1 ∨ G s = -1) :
    fderiv ℂ G p = 0 := by
  rw [(sign_gain_locally_constant G p hG hsign).fderiv_eq]
  exact (hasFDerivAt_const (G p) p).fderiv

lemma sign_gain_area_zero (η G : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (hG : ContinuousAt G p) (hsign : ∀ᶠ s in 𝓝 p, G s = 1 ∨ G s = -1) :
    ProveWalk.areaCoefficient η G p = 0 := by
  unfold ProveWalk.areaCoefficient
  rw [sign_gain_derivative_zero G p hG hsign]
  simp

end HarperSquare.MeanSteps
