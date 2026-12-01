import HarperSquare.Core
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open Filter Set
open scoped Topology
namespace HarperSquare.RowProofs

theorem sin_ne_at_punctured_stop (k : ℝ) (hk : Real.sin k = 0) :
    ∀ᶠ a in 𝓝[≠] k, Real.sin a ≠ 0 := by
  have hc : Real.cos k ≠ 0 := by
    have h := Real.sin_sq_add_cos_sq k
    rw [hk] at h
    intro hc
    norm_num [hc] at h
  exact (Real.hasDerivAt_sin k).eventually_ne hc

end HarperSquare.RowProofs
