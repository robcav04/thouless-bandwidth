import HarperSquare.KernelIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set Polynomial
namespace HarperSquare

def referenceDensity (lam : ℝ) : ℝ :=
  if |lam| < 1 then |lam| *M lam/(Real.pi*Real.sqrt (1-lam^2)) else 0

end HarperSquare
