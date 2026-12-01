import HarperSquare.LayerSteps.LegendreGeneratingFull

/-! The Laplace formula declarations, proved by Proposition 8.2, Step 2.
They occur after the generating-integral helpers to avoid a circular
import through Layers. -/
noncomputable section
open MeasureTheory

namespace HarperSquare.LayerProofs

/-- Proposition 8.2, Step 2: sum the geometric series under the angular
integral, evaluate the inverse square root, and identify coefficients. -/
theorem laplace_legendre (a : ℝ) (ha : |a| ≤ 1) (d : ℕ) :
    laplace (a:ℂ) (-Complex.I*(Real.sqrt (1-a^2):ℂ)) d = (LegendreValue d a:ℂ) := by
  simpa [laplace, LayerSteps.angularPower, sub_eq_add_neg, neg_mul] using
    LayerSteps.laplace_generating_full a ha d

end HarperSquare.LayerProofs

namespace HarperSquare

/-- Proposition 8.2, Step 2: Laplace's integral in the printed sine
convention, obtained from the generating display. -/
theorem prop12_legendre_laplace (a : ℝ) (ha : |a| ≤ 1) (d : ℕ) :
    (LegendreValue d a:ℂ) = (2*Real.pi:ℂ)⁻¹ *
      ∫ α in (0:ℝ)..2*Real.pi,
        ((a:ℂ)-Complex.I*(Real.sqrt (1-a^2):ℂ)*(Real.sin α:ℂ))^d := by
  simpa [LayerProofs.laplace, sub_eq_add_neg, neg_mul] using
    (LayerProofs.laplace_legendre a ha d).symm

end HarperSquare
