import HarperSquare.LayerProofs.Algebra
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.LayerProofs

theorem legendre_one : ∀ d : ℕ, LegendreValue d 1 = 1
  | 0 => rfl
  | 1 => rfl
  | d+2 => by
    rw [LegendreValue, legendre_one (d+1), legendre_one d]
    push_cast
    field_simp
    ring

theorem legendre_neg_one : ∀ d : ℕ, LegendreValue d (-1) = (-1:ℝ)^d
  | 0 => rfl
  | 1 => by norm_num [LegendreValue]
  | d+2 => by
    rw [LegendreValue, legendre_neg_one (d+1), legendre_neg_one d]
    push_cast
    simp only [pow_succ]
    field_simp
    ring

theorem legendre_zero_odd (n : ℕ) : LegendreValue (2*n+1) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, LegendreValue, ih]
    ring

theorem legendre_zero_even (n : ℕ) : LegendreValue (2*n) 0 = (-1:ℝ)^n * bin n := by
  induction n with
  | zero => norm_num [LegendreValue, bin]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega, LegendreValue, ih, pow_succ]
    have hb := bin_recurrence n
    push_cast at hb ⊢
    field_simp
    linear_combination (-1:ℝ)^n * hb

def laplace (a b : ℂ) (d : ℕ) : ℂ :=
  (2*Real.pi:ℂ)⁻¹ * ∫ α in (0:ℝ)..2*Real.pi, (a+b*(Real.sin α:ℂ))^d

-- laplace_legendre is proved by the Proposition 8.2 generating display in
-- LayerSteps/LaplaceFormula.lean, after the angular integral helpers.

end HarperSquare.LayerProofs
