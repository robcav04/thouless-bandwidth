import HarperSquare.ProveEdges.EnergyContour

noncomputable section
open scoped Topology
open Filter Set MeasureTheory Complex
namespace HarperSquare.ProveEdges

def upperPuncture (a : ℂ) : Set ℂ := {w | 0 ≤ (w-a).im ∧ w ≠ a}

def clockwiseBoundaryArc (F : ℂ → ℂ) (a : ℂ) (r : ℝ) : ℂ :=
  ∫ θ in Real.pi..0, (circleMap 0 r θ*Complex.I)*F (a+circleMap 0 r θ)

end HarperSquare.ProveEdges
