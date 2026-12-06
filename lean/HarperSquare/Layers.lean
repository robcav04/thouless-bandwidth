import HarperSquare.Clock
import HarperSquare.LayerProofs.Algebra
import HarperSquare.LayerProofs.Symmetry
import HarperSquare.LayerProofs.Legendre
import HarperSquare.LayerProofs.Chords
import HarperSquare.LayerProofs.ExchangeValues
import HarperSquare.LayerProofs.Ballistic
import HarperSquare.LayerProofs.ProductBounds
import HarperSquare.LayerProofs.Norms
import HarperSquare.Core
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import HarperSquare.LayerProofs.LaurentMean
import Mathlib.Analysis.Complex.Liouville
import HarperSquare.LayerProofs.FourierStop
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import HarperSquare.LayerProofs.MovingRoot
import HarperSquare.LayerProofs.ClockAnalytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import HarperSquare.LayerProofs.SignJet
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Basic
import HarperSquare.LayerProofs.LayerCoordinate
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import HarperSquare.LayerProofs.CoefficientJet
import HarperSquare.LayerProofs.FourierParity
import HarperSquare.LayerProofs.CauchyFourier

noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare

def Allowed (d : ℕ) (ℓ : ℤ) : Prop := ∃ n : ℕ, d = ℓ.natAbs + 2*n

/-- Proposition 5.5: stop exchange gives the level parity of each Fourier coefficient. -/
theorem prop11_layer_symmetry (f : Flux) (ℓ : ℤ) (t : ℝ) (ht : |t| < 4) :
    B f ℓ (-t) = (-1:ℂ)^ℓ * B f ℓ t :=
  LayerProofs.layer_level_parity f ℓ t ht

/-- Odd-denominator consequence of Proposition 5.5 and trace parity: the running
response is even in level. -/
theorem prop11_odd_response (f : Flux) (hq : Odd f.q) (k t : ℝ) (ht : |t| < 4) :
    R f k (-t) = R f k t :=
  LayerProofs.odd_level_symmetry f hq k t ht

theorem prop11_odd_layers (f : Flux) (hq : Odd f.q) (ℓ : ℤ) (hℓ : Odd ℓ)
    (t : ℝ) (ht : |t| < 4) : B f ℓ t = 0 := by
  have hb : B f ℓ (-t) = B f ℓ t := by
    unfold B
    simp_rw [prop11_odd_response f hq _ t ht]
  have hs := prop11_layer_symmetry f ℓ t ht
  rw [hℓ.neg_one_zpow] at hs
  rw [hb] at hs
  linear_combination hs/2

-- prop12_legendre_laplace (Proposition 8.2, Step 2) is proved in
-- LayerSteps/LaplaceFormula.lean, after the generating-integral helpers.

/-- Proposition 8.2, Step 2: Legendre endpoint values for even denominators,
also recorded in Theorem 3.2(iv). -/
theorem prop12_legendre_endpoints (d : ℕ) :
    LegendreValue d 1 = 1 ∧ LegendreValue d (-1) = (-1:ℝ)^d :=
  ⟨LayerProofs.legendre_one d, LayerProofs.legendre_neg_one d⟩

/-- Proposition 8.2, Step 2: Legendre central values for odd denominators,
also recorded in Theorem 3.2(iv). -/
theorem prop12_legendre_centre (n : ℕ) :
    LegendreValue (2*n+1) 0 = 0 ∧ LegendreValue (2*n) 0 = (-1:ℝ)^n * bin n :=
  ⟨LayerProofs.legendre_zero_odd n, LayerProofs.legendre_zero_even n⟩

/-- Proposition 8.1, Step 1: at the frozen exchange point every stay vanishes. -/
theorem prop12_row_at_I (f : Flux) (z : ℂ) (j : ℕ) :
    Frow f Complex.I z (-1) j =
      !![0, Complex.I*(1-omega f^j); Complex.I*(1-(omega f^j)⁻¹), 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Frow, rowOver, Complex.inv_I, div_eq_mul_inv] <;> ring

/-- Proposition 8.1, Step 1: the odd-denominator frozen open product. -/
theorem prop12_open_odd (f : Flux) (hq : Odd f.q) (z : ℂ) :
    O f Complex.I z = !![zOdd f, 0; 0, (zOdd f)⁻¹] :=
  LayerProofs.O_at_I_odd f hq z

/-- Proposition 8.1, Step 1: the even-denominator frozen open product. -/
theorem prop12_open_even (f : Flux) (hq : Even f.q) (z : ℂ) :
    O f Complex.I z = !![0, beta f; beta f, 0] :=
  LayerProofs.O_at_I_even f hq z

structure LayerMeasurements : Prop where
  support : ∀ f ℓ d, ¬Allowed d ℓ → layerTaylor f ℓ d = 0
  bound : ∀ f ℓ d, ℓ.natAbs ≤ d → ‖layerTaylor f ℓ d‖ ≤
    (4/3:ℝ)^(d+2)*(12*Lambda f)^(d-ℓ.natAbs) /
      ((4:ℝ)^d*(f.q:ℝ)^ℓ.natAbs)
  ballistic : ∀ (f : Flux) (d : ℕ), (8*f.q : ℂ)^d * layerTaylor f (d:ℤ) d = (LegendreValue d (chi f) : ℂ)
  stop_coefficients : ∀ f d, ((taylor (g f) d : ℝ) : ℂ) = 4^d *
    ∑ ℓ ∈ Finset.Icc (-(d:ℤ)) (d:ℤ), layerTaylor f ℓ d
  odd_layers : ∀ f, Odd f.q → ∀ ℓ : ℤ, Odd ℓ → ∀ t, |t| < 4 → B f ℓ t = 0

/- The Proposition 8.2 bound and section7_measurements are assembled
   in ProveRates/BoundAssembly after the regular-coordinate proof, which avoids
   a Layers -> Interfaces -> PreprintCentral dependency cycle. -/
end HarperSquare
