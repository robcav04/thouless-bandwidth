import HarperSquare.ProveWalk.FixedLocusPoints
import Mathlib.Order.Filter.Finite

/-! Proposition 7.3 Step 1: perturb the fixed z-coordinate
away from its finite critical list. The odd tuning chooses a sufficiently
large radius; the even tuning chooses a unit point arbitrarily near one. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma large_unit_multiple_avoids (ζ : ℂ) (hζ : ‖ζ‖ = 1) (bad : Finset ℂ) (R : ℝ)
    (hR : (∑ z ∈ bad, ‖z‖)+1 < R) : ζ*(R:ℂ) ∉ bad := by
  have hsum : 0 ≤ ∑ z ∈ bad, ‖z‖ := Finset.sum_nonneg (fun z hz => norm_nonneg z)
  have hpos : 0 < R := by linarith
  intro he
  have hle := Finset.single_le_sum (fun z hz => norm_nonneg z) he
  rw [norm_mul,hζ,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,one_mul] at hle
  linarith

lemma unit_circle_avoid_finite_near_one (bad : Finset ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ 0 < z.re ∧ ‖z-1‖ < ε ∧ z ∉ bad := by
  have hd : HasDerivAt phase Complex.I (0:ℝ) := by
    simpa only [phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using RowProofs.phase_hasDerivAt 0
  have hAvoid : ∀ᶠ δ : ℝ in 𝓝[≠] 0, ∀ z ∈ bad, phase δ ≠ z :=
    (Filter.eventually_all_finset bad).mpr (fun z hz => hd.eventually_ne (c := z) Complex.I_ne_zero)
  have hClose : ∀ᶠ δ : ℝ in 𝓝 0, ‖phase δ-1‖ < ε := by
    have hc : ContinuousAt (fun δ : ℝ => ‖phase δ-1‖) 0 := (hd.continuousAt.sub continuousAt_const).norm
    have h0 : ‖phase (0:ℝ)-1‖ < ε := by simpa [phase] using hε
    exact hc.preimage_mem_nhds (isOpen_Iio.mem_nhds h0)
  have hSmall : ∀ᶠ δ : ℝ in 𝓝 0, δ < Real.pi/2 := isOpen_Iio.mem_nhds (by positivity : (0:ℝ)<Real.pi/2)
  obtain ⟨δ,hδAvoid,hδClose,hδSmall,hδPos⟩ :=
    ((hAvoid.filter_mono (nhdsGT_le_nhdsNE (0:ℝ))).and
      ((hClose.filter_mono nhdsWithin_le_nhds).and
        ((hSmall.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
  have hδ0 : 0 < δ := hδPos
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hδSmall⟩
  refine ⟨phase δ,?_,?_,hδClose,?_⟩
  · simp [phase,Complex.norm_exp]
  · simpa only [phase,Complex.exp_ofReal_mul_I_re] using hcos
  · intro hz
    exact hδAvoid (phase δ) hz rfl

end HarperSquare.ProveWalk
