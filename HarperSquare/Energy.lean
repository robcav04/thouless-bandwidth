import HarperSquare.EdgeSteps.ContourRepresentation

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare

/-- Proposition 9.2: the indented energy contour, coarea, centre normalisation
and dominated endpoint limits. -/
theorem prop2 (f : Flux) : FoldFacts f :=
  EdgeSteps.contour_fold_facts f

end HarperSquare
