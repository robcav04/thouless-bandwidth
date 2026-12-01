import HarperSquare.PreprintCentral
import HarperSquare.MainSteps.FourierCoefficients
import HarperSquare.MainSteps.OddHarmonics

/-! Theorem 3.2(iv) and Corollary 3.5: assemble the regular-coordinate
Taylor conclusions, locally uniform Fourier coefficient extraction, and
the paired imaginary Poisson kernel. Coefficients here use t=4x. -/
noncomputable section
namespace HarperSquare

/-- Proposition 8.2, in the original level-t Taylor convention.
Multiplying by 4^d gives precisely the displayed bound for [x^d]Bℓ(4x). -/
theorem prop12_bound (f : Flux) (ℓ : ℤ) (d : ℕ) (hd : ℓ.natAbs ≤ d) :
    ‖layerTaylor f ℓ d‖ ≤ (4/3:ℝ)^(d+2) *
      (12*Lambda f)^(d-ℓ.natAbs) / ((4:ℝ)^d*(f.q:ℝ)^ℓ.natAbs) := by
  -- Proposition 8.2, the same Cauchy bound in the original t=4x
  -- convention. Dividing its degree-d coefficient by 4^d changes conventions.
  have hh := Preprint.central_cost_bound f ℓ d hd
  rw [Preprint.scaledLayerTaylor_eq_four_pow,norm_mul,norm_pow,Complex.norm_ofNat] at hh
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  apply (le_div_iff₀ (mul_pos (by positivity : (0:ℝ) < 4^d) (pow_pos hq _))).mpr
  have ht := (le_div_iff₀ (pow_pos hq ℓ.natAbs)).mp hh
  nlinarith

/-- Theorem 3.2(iv), Corollary 3.5, and Appendix B.4: faithful proof inputs. -/
theorem section7_measurements : LayerMeasurements :=
  ⟨MainSteps.layer_support, prop12_bound, MainSteps.layer_ballistic,
    MainSteps.stopped_coefficients, MainSteps.odd_layers⟩


end HarperSquare

