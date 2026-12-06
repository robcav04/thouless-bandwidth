import HarperSquare.Core
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open scoped ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial

namespace HarperSquare.LayerProofs

theorem bin_recurrence (n : ℕ) :
    (2*(n+1) : ℝ) * bin (n+1) = (2*n+1 : ℝ) * bin n := by
  have h : ((n+1 : ℕ) : ℝ) * (Nat.centralBinom (n+1) : ℝ) =
      2 * (2*(n:ℝ)+1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp only [bin, ← Nat.centralBinom_eq_two_mul_choose, pow_succ]
  push_cast at h ⊢
  field_simp
  nlinarith

end HarperSquare.LayerProofs
