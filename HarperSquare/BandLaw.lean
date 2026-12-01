import HarperSquare.Examples
import HarperSquare.PreprintRotation

namespace HarperSquare

/-- §3 deduction of Theorems 1.1 and 1.3, Corollaries 1.2 and 3.5. -/
theorem band_law : BandwidthTheorem ∧ DensityTheorem :=
  prop4 prop7 mean_interface.mean section7_measurements input_rotation_interface.1

/-- §1, Corollary 1.2 and Theorem 1.3: bandwidth limit and strict parity. -/
theorem bandwidth_theorem : BandwidthTheorem := band_law.1

/-- Theorems 1.1 and 1.3, with the central coefficients of Corollary 3.5. -/
theorem density_theorem : DensityTheorem := band_law.2

theorem bandwidth_uniform : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ,
    ∀ f : Flux, Q ≤ f.q → |bandwidth f-target| < ε := bandwidth_theorem.uniform_limit

/-- The same uniform limit with the reduced p,q quantifiers unpacked. -/
theorem bandwidth_uniform_reduced : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ,
    ∀ (p q : ℕ) (hq : 0 < q) (hcop : Nat.Coprime p q) (hp : p < q),
      Q ≤ q → |bandwidth ⟨p,q,hq,hcop,hp⟩-target| < ε := by
  intro ε hε
  obtain ⟨Q,hQ⟩ := bandwidth_uniform ε hε
  exact ⟨Q,fun p q hq hc hp hlarge => hQ ⟨p,q,hq,hc,hp⟩ hlarge⟩

#print axioms bandwidth_theorem
#print axioms density_theorem

end HarperSquare
