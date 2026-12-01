import HarperSquare.Core
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open scoped Topology
open Filter Set Polynomial
namespace HarperSquare.ProveEdges

/-- Proposition 9.5: a continuous simple energy branch differentiates
the Chambers level equation. This also identifies the ordered branch
with the local inverse chart, without assuming differentiability. -/
lemma moving_root_hasDeriv (p : ℝ[X]) (e l : ℝ → ℝ) (γ d : ℝ)
    (he : ContinuousAt e γ) (hl : ∀ᶠ t in 𝓝 γ, p.eval (e t) = l t)
    (hp : p.derivative.eval (e γ) ≠ 0) (hd : HasDerivAt l d γ) :
    HasDerivAt e (d/p.derivative.eval (e γ)) γ := by
  have ha : AnalyticAt ℝ p.eval (e γ) := analyticAt_id.aeval_polynomial _
  have hp' : deriv p.eval (e γ) ≠ 0 := by simpa using hp
  let inv := ha.hasStrictDerivAt.localInverse _ _ _ hp'
  have hleft : ∀ᶠ E in 𝓝 (e γ), inv (p.eval E) = E :=
    ha.hasStrictDerivAt.eventually_left_inverse hp'
  have h0 : p.eval (e γ) = l γ := hl.self_of_nhds
  have hi : HasDerivAt inv (p.derivative.eval (e γ))⁻¹ (l γ) := by
    rw [← h0]
    simpa only [Polynomial.deriv] using (ha.hasStrictDerivAt.to_localInverse hp').hasDerivAt
  have hsame : e =ᶠ[𝓝 γ] (fun t => inv (l t)) := by
    filter_upwards [he.tendsto.eventually hleft, hl] with t ht hlt
    rw [← hlt, ht]
  simpa only [div_eq_mul_inv, mul_comm] using
    (hi.comp γ hd).congr_of_eventuallyEq hsame

lemma cosine_mem_band (γ : ℝ) (hγ : γ ∈ Ioo 0 Real.pi) : Real.cos γ ∈ band := by
  constructor
  · simpa only [Real.cos_pi] using
      Real.cos_lt_cos_of_nonneg_of_le_pi hγ.1.le le_rfl hγ.2
  · simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 0) hγ.2.le hγ.1

/-- The nonzero continuous inverse-slope denominator keeps one sign on
the wrap interval, as used in Proposition 9.5. -/
lemma nonzero_constant_sign (h : ℝ → ℝ) (s : Set ℝ) (hs : OrdConnected s)
    (hc : ContinuousOn h s) (hn : ∀ t ∈ s, h t ≠ 0) (a : ℝ) (ha : a ∈ s) :
    (0 < h a → ∀ t ∈ s, 0 < h t) ∧ (h a < 0 → ∀ t ∈ s, h t < 0) := by
  have hcross (t : ℝ) (ht : t ∈ s) (hz : 0 ∈ uIcc (h a) (h t)) : False := by
    have hsub : uIcc a t ⊆ s := hs.uIcc_subset ha ht
    obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (hc.mono hsub) hz
    exact hn u (hsub hu) hu0
  constructor
  · intro hp t ht
    by_contra hh
    have hneg : h t ≤ 0 := le_of_not_gt hh
    apply hcross t ht
    rw [uIcc_of_ge (by linarith : h t ≤ h a)]
    exact ⟨hneg, hp.le⟩
  · intro hm t ht
    by_contra hh
    have hpos : 0 ≤ h t := le_of_not_gt hh
    apply hcross t ht
    rw [uIcc_of_le (by linarith : h a ≤ h t)]
    exact ⟨hm.le, hpos⟩

/-- Dividing a right-hand secant bound by its positive interval length
and taking the derivative limit, as in the last paragraph of 9.5. -/
lemma deriv_le_of_right_secants (F : ℝ → ℝ) (x A C : ℝ)
    (hd : HasDerivAt F A x)
    (hb : ∀ᶠ y in 𝓝[>] x, F y-F x ≤ C*(y-x)) : A ≤ C := by
  apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x))
  filter_upwards [self_mem_nhdsWithin, hb] with y hy hbound
  rw [slope_def_field]
  exact (div_le_iff₀ (sub_pos.mpr hy)).mpr hbound

end HarperSquare.ProveEdges
