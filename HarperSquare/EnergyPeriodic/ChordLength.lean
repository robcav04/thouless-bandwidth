import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Chord length on the unit circle

A trigonometric identity, `|1 - e^{2ix}| = 2 |sin x|`: the chord length between
points of the unit circle, used for instance for the bond lengths
`h_j = |1 - ω^j|` of the cut path (Lemma 2.2).
-/

set_option autoImplicit false
noncomputable section

namespace AMOBackground.ChordLength

/-- Exact chord length on the complex unit circle, at a doubled real angle. -/
theorem norm_one_sub_exp_double (x : ℝ) :
    ‖(1 : ℂ) - Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I)‖ =
      2 * |Real.sin x| := by
  have hsq : ‖(1 : ℂ) - Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.sin x) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hform :
        (1 : ℂ) - ((Real.cos (2 * x) : ℂ) + (Real.sin (2 * x) : ℂ) * Complex.I) =
          ((1 - Real.cos (2 * x) : ℝ) : ℂ) +
            ((-Real.sin (2 * x) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hform, Complex.normSq_add_mul_I]
    have htrig := Real.sin_sq_add_cos_sq (2 * x)
    have hdouble := Real.cos_two_mul' x
    have hunit := Real.sin_sq_add_cos_sq x
    nlinarith
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))).mp
  simpa only [mul_pow, sq_abs] using hsq

end AMOBackground.ChordLength

end
