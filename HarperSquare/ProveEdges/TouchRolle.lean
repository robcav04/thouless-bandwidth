import HarperSquare.EdgeSteps.Rolle
import HarperSquare.EdgeSteps.RolleCurvature
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open scoped Topology
open Polynomial Filter Set
namespace HarperSquare.ProveEdges

/-- Proposition 9.2, Step 2e: Rolle exhausts all q-1 critical points
between consecutive central roots. Each is simple, and the unique
critical point in its gap bends toward the band. -/
lemma touch_curvature_inward_rolle (f : Flux) (s E : ℝ) (hs : s = -1 ∨ s = 1)
    (hlevel : (P f).eval E = 4*s) (hder : (P f).derivative.eval E = 0) :
    s*(P f).derivative.derivative.eval E < 0 := by
  exact EdgeSteps.touch_curvature_from_rolle f (prop1_polynomial f).2.1
    (path_centre_simple f) s E hs hlevel hder

end HarperSquare.ProveEdges
