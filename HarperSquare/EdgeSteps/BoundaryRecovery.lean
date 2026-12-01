import HarperSquare.EdgeSteps.BoundaryCoordinates

noncomputable section
namespace HarperSquare.EdgeSteps

/-- The angular Jacobian recovers the finite-flux exterior density on
each reciprocal component, with ordinary positive Lebesgue measure. -/
lemma finite_boundary_density_readout (f : Flux) (lam : ℝ)
    (hzero : lam ≠ 0) (hlam : |lam| < 1) :
    g f (1/lam)*(|deriv Real.arccos lam|/Real.pi) = foldDensity f lam := by
  rw [boundary_angle_jacobian lam hlam,foldDensity,
    if_pos (show 0 < |lam| ∧ |lam| < 1 from ⟨abs_pos.mpr hzero,hlam⟩)]
  ring

/-- The same boundary-angle change recovers the atom-free reference
density from its exterior real part abs(lam)*M(lam). -/
lemma reference_boundary_density_readout (lam : ℝ) (hlam : |lam| < 1) :
    (|lam| * M lam)*(|deriv Real.arccos lam|/Real.pi) = referenceDensity lam := by
  rw [boundary_angle_jacobian lam hlam,referenceDensity,if_pos hlam]
  ring

end HarperSquare.EdgeSteps

