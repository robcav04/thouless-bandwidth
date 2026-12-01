import HarperSquare.ProveEdges.ContourSum

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.EdgeSteps

/-- Proposition 9.2, Steps 1--3. The existing contour modules evaluate
the gap and band boundaries and all indented arcs, then apply coarea and
the reciprocal Jacobian. The resulting two coefficients are the actual
touch sums. The assembly lemma uses bounded-height dominated convergence,
integrates the two Dirac masses, and sets x=0 for probability. Its proof
uses no harmonic reconstruction. -/
theorem contour_fold_facts (f : Flux) : FoldFacts f := by
  have hbal := ProveEdges.touching_contour_balance f
  apply prop2_of_affine_remainder f
    (ProveEdges.touchingMass f (-1)+ProveEdges.touchingMass f 1)
    (ProveEdges.touchingMass f 1-ProveEdges.touchingMass f (-1))
  intro x hx
  rw [hbal x hx]
  ring

end HarperSquare.EdgeSteps
