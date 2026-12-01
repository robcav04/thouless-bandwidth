import HarperSquare.Core
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Field.Lemmas

/-! The reciprocal coordinate at the stopped branches in Proposition 7.2,
Step 1. On the compactified coordinate line it exchanges zero and infinity. -/
noncomputable section
open Set Filter Metric Bornology
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

def sphereInv (p : OnePoint ℂ) : OnePoint ℂ := by
  classical
  exact p.elim ((0:ℂ) : OnePoint ℂ) (fun z => if z=0 then ∞ else ((z⁻¹:ℂ) : OnePoint ℂ))

@[simp] theorem sphereInv_infty : sphereInv ∞ = ((0:ℂ) : OnePoint ℂ) := rfl
@[simp] theorem sphereInv_zero : sphereInv ((0:ℂ) : OnePoint ℂ) = ∞ := by simp [sphereInv]

theorem sphereInv_coe (z : ℂ) (hz : z ≠ 0) : sphereInv (z : OnePoint ℂ) = ((z⁻¹:ℂ) : OnePoint ℂ) := by
  simp [sphereInv,hz]

theorem sphereInv_involutive : Function.Involutive sphereInv := by
  intro p
  cases p using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z=0
    · subst z; simp
    · rw [sphereInv_coe z hz,sphereInv_coe z⁻¹ (inv_ne_zero hz),inv_inv]

theorem sphereInv_continuous : Continuous sphereInv := by
  apply continuous_iff_continuousAt.mpr
  intro p
  cases p using OnePoint.rec with
  | infty =>
    apply OnePoint.continuousAt_infty'.mpr
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (coclosedCompact ℂ) (𝓝 (0:ℂ)) := by
      rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have hs : Tendsto (fun z : ℂ => ((z⁻¹:ℂ) : OnePoint ℂ)) (coclosedCompact ℂ)
        (𝓝 ((0:ℂ) : OnePoint ℂ)) :=
      OnePoint.isOpenEmbedding_coe.continuous.continuousAt.tendsto.comp hinv
    have hne : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
      filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0:ℝ))] with z hz
      exact norm_pos_iff.mp hz
    apply hs.congr'
    filter_upwards [hne] with z hz
    exact (sphereInv_coe z hz).symm
  | coe z =>
    apply OnePoint.continuousAt_coe.mpr
    change ContinuousAt (fun t : ℂ => sphereInv (t : OnePoint ℂ)) z
    by_cases hz : z=0
    · subst z
      rw [ContinuousAt,sphereInv_zero,← nhdsNE_sup_pure (0:ℂ)]
      apply Tendsto.sup
      · have hs : Tendsto (fun z : ℂ => ((z⁻¹:ℂ) : OnePoint ℂ)) (𝓝[≠] (0:ℂ)) (𝓝 ∞) := by
          have hcoe : Tendsto ((↑) : ℂ → OnePoint ℂ) (cobounded ℂ) (𝓝 ∞) := by
            simpa only [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] using
              (OnePoint.tendsto_coe_infty (X := ℂ))
          exact hcoe.comp tendsto_inv₀_nhdsNE_zero
        apply hs.congr'
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (sphereInv_coe z hz).symm
      · simpa only [sphereInv_zero] using
          tendsto_pure_nhds (fun t : ℂ => sphereInv (t : OnePoint ℂ)) 0
    · have hi : ContinuousAt (fun t : ℂ => ((t⁻¹:ℂ) : OnePoint ℂ)) z :=
        OnePoint.isOpenEmbedding_coe.continuous.continuousAt.comp (continuousAt_inv₀ hz)
      rw [ContinuousAt,sphereInv_coe z hz]
      apply hi.tendsto.congr'
      filter_upwards [continuous_id.continuousAt.eventually_ne hz] with t ht
      exact (sphereInv_coe t ht).symm

def sphereValue (p : OnePoint ℂ) : ℂ := p.elim 0 id

@[simp] theorem sphereValue_coe (z : ℂ) : sphereValue (z : OnePoint ℂ) = z := rfl
@[simp] theorem sphereValue_infty : sphereValue ∞ = 0 := rfl

theorem sphereValue_continuousOn :
    ContinuousOn sphereValue (range ((↑) : ℂ → OnePoint ℂ)) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun p : range ((↑) : ℂ → OnePoint ℂ) => sphereValue p)
  let e := OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph (X := ℂ)
  have he : (fun p : range ((↑) : ℂ → OnePoint ℂ) => sphereValue p) = e.symm := by
    funext p
    have hp : ((e.symm p:ℂ) : OnePoint ℂ) = p.val := congrArg Subtype.val (e.apply_symm_apply p)
    rw [← hp]
    rfl
  rw [he]
  exact e.symm.continuous

theorem sphereValue_continuousAt (p : OnePoint ℂ) (hp : p ≠ ∞) : ContinuousAt sphereValue p := by
  have hmem : p ∈ range ((↑) : ℂ → OnePoint ℂ) := by
    cases p using OnePoint.rec with
    | infty => exact (hp rfl).elim
    | coe z => exact ⟨z,rfl⟩
  exact sphereValue_continuousOn.continuousAt (OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds hmem)

end HarperSquare.ProveFlow
