import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic

/-! The continuity and integer-period calibration in
Proposition 6.5, Step 3. The geometric period condition is a hypothesis,
so this helper does not assume or use the physical circuit theorem. -/
set_option autoImplicit false
noncomputable section
open Set Topology
namespace HarperSquare.ProveWalk

lemma integer_ratio_constant {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    (r : E → ℝ) (hr : Continuous r) (U : Set E) (hU : Dense U)
    (hInt : ∀ x ∈ U, ∃ n : ℤ, r x = n) (x₀ x : E) : r x = r x₀ := by
  classical
  have hc : IsClosed {x | r x ∈ Set.range ((↑) : ℤ → ℝ)} :=
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage hr
  have hsub : U ⊆ {x | r x ∈ Set.range ((↑) : ℤ → ℝ)} := by
    intro y hy
    obtain ⟨n,hn⟩ := hInt y hy
    exact ⟨n,hn.symm⟩
  have hall : ∀ y : E, ∃ n : ℤ, (n:ℝ) = r y := by
    intro y
    exact hc.closure_subset_iff.mpr hsub (hU y)
  let n : E → ℤ := fun y => Classical.choose (hall y)
  have he : ∀ y, (n y:ℝ) = r y := fun y => Classical.choose_spec (hall y)
  have hn : Continuous n :=
    Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr (by
      simpa only [Function.comp_def,he] using hr)
  have hnconst := ((IsLocallyConstant.iff_continuous n).mpr hn).apply_eq_of_preconnectedSpace x x₀
  rw [← he x,← he x₀,hnconst]

lemma calibrate_periods {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    (c : ℝ) (hc : c ≠ 0) (T P : E → ℝ) (hT : Continuous T) (hP : Continuous P)
    (hP0 : ∀ x, P x ≠ 0) (U : Set E) (hU : Dense U)
    (hper : ∀ x ∈ U, ∃ n : ℤ, c*T x = (n:ℝ)*P x)
    (x₀ : E) (hzero : T x₀ = P x₀) : ∀ x, T x = P x := by
  have hratio : Continuous (fun x => c*T x/P x) :=
    (continuous_const.mul hT).div hP hP0
  have hInt : ∀ x ∈ U, ∃ n : ℤ, c*T x/P x = n := by
    intro x hx
    obtain ⟨n,hn⟩ := hper x hx
    exact ⟨n,(div_eq_iff (hP0 x)).mpr hn⟩
  intro x
  have he := integer_ratio_constant (fun x => c*T x/P x) hratio U hU hInt x₀ x
  rw [hzero,mul_div_cancel_right₀ c (hP0 x₀)] at he
  apply mul_left_cancel₀ hc
  exact (div_eq_iff (hP0 x)).mp he

end HarperSquare.ProveWalk
