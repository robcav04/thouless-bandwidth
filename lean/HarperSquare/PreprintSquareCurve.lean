import HarperSquare.PreprintFlow
import HarperSquare.ProveCircuit.SquareGlobal
import Mathlib.Topology.Constructions.SumProd

/-! Lemma 6.4(ii): an explicit compactification of R²=(1+u²)²-4x²u².
The second affine chart is v=1/u, S=R/u².  Its two v=0 points
are the two points over infinity.  No generic 'some compact space' stands
in for this curve. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.Preprint

def squareQuartic (x : ℝ) (u : ℂ) : ℂ := (1+u^2)^2-4*(x:ℂ)^2*u^2
def SquarePatch (x : ℝ) := {p : Pair | p.2^2 = squareQuartic x p.1}
def SquareTransition (x : ℝ) (a b : Bool × SquarePatch x) : Prop :=
  a.1 ≠ b.1 ∧ a.2.val.1 ≠ 0 ∧ b.2.val.1 = (a.2.val.1)⁻¹ ∧
    b.2.val.2 = a.2.val.2/a.2.val.1^2
abbrev SquareCurve (x : ℝ) := Quotient (Relation.EqvGen.setoid (SquareTransition x))
def squarePatchMap (x : ℝ) (side : Bool) (p : SquarePatch x) : SquareCurve x :=
  Quotient.mk _ (side,p)
def squareVelocity (x : ℝ) (side : Bool) (p : Pair) : Pair :=
  if side then (p.2/2,p.1*(1+p.1^2)-2*(x:ℂ)^2*p.1)
  else (-p.2/2,-p.1*(1+p.1^2)+2*(x:ℂ)^2*p.1)

/-- Holomorphic nowhere-zero time form, written locally in ambient coordinates.
The formula on nonbranch points is ±2du/R; its analytic extension across
branch points is required, rather than assigned a totalised quotient. -/
def SquareRegularTime (x : ℝ) (side : Bool) (p : SquarePatch x) : Prop :=
  ∃ U : Set Pair, IsOpen U ∧ p.val ∈ U ∧
    ∃ η : Pair → (Pair →L[ℂ] ℂ), AnalyticOnNhd ℂ η U ∧
      ∀ a ∈ U, a.2^2 = squareQuartic x a.1 →
        η a (squareVelocity x side a) = 1 ∧
        ∀ v : Pair, a.2 ≠ 0 →
          2*a.2*v.2 = (4*a.1*(1+a.1^2)-8*(x:ℂ)^2*a.1)*v.1 →
          η a v = (if side then 2 else -2)*v.1/a.2

/-- Lemma 6.4(ii): the concrete quartic gives one compact Hausdorff smooth
complex curve; its dual elapsed-time differential is holomorphic everywhere
and has no zero. Both affine charts, including both infinity points, are covered. -/
theorem one_site_compactification (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    CompactSpace (SquareCurve x) ∧ T2Space (SquareCurve x) ∧ PreconnectedSpace (SquareCurve x) ∧
    (∀ side, Topology.IsOpenEmbedding (squarePatchMap x side)) ∧
    (∀ side (p : SquarePatch x), squareVelocity x side p.val ≠ 0 ∧
      SquareRegularTime x side p) ∧
    (∀ p : SquareCurve x, ∃ side a, squarePatchMap x side a = p) := by
  -- Lemma 6.4(ii). The reciprocal
  -- charts compactify the two sheets over the sphere; their branch points
  -- join the sheets. Radical coordinates give the analytic nonzero time form.
  -- The infrastructure uses definitionally identical concrete objects.
  exact ProveCircuit.square_compactification x hx

end HarperSquare.Preprint

