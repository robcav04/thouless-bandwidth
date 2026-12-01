import HarperSquare.PreprintFlow
import Mathlib.Topology.Constructions.SumProd

/-! Concrete objects for Lemma 6.4(ii), definitionally equal to the public
objects in PreprintSquareCurve. Keeping the proof infrastructure before
that statement avoids a circular import. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveCircuit
open HarperSquare.Preprint

abbrev quartic (x : ℝ) (u : ℂ) : ℂ := (1+u^2)^2-4*(x:ℂ)^2*u^2
abbrev Patch (x : ℝ) := {p : Pair | p.2^2 = quartic x p.1}
abbrev Transition (x : ℝ) (a b : Bool × Patch x) : Prop :=
  a.1 ≠ b.1 ∧ a.2.val.1 ≠ 0 ∧ b.2.val.1 = (a.2.val.1)⁻¹ ∧
    b.2.val.2 = a.2.val.2/a.2.val.1^2
abbrev Curve (x : ℝ) := Quotient (Relation.EqvGen.setoid (Transition x))
abbrev patchMap (x : ℝ) (side : Bool) (p : Patch x) : Curve x :=
  Quotient.mk _ (side,p)
abbrev velocity (x : ℝ) (side : Bool) (p : Pair) : Pair :=
  if side then (p.2/2,p.1*(1+p.1^2)-2*(x:ℂ)^2*p.1)
  else (-p.2/2,-p.1*(1+p.1^2)+2*(x:ℂ)^2*p.1)
abbrev RegularTime (x : ℝ) (side : Bool) (p : Patch x) : Prop :=
  ∃ U : Set Pair, IsOpen U ∧ p.val ∈ U ∧
    ∃ η : Pair → (Pair →L[ℂ] ℂ), AnalyticOnNhd ℂ η U ∧
      ∀ a ∈ U, a.2^2 = quartic x a.1 →
        η a (velocity x side a) = 1 ∧
        ∀ v : Pair, a.2 ≠ 0 →
          2*a.2*v.2 = (4*a.1*(1+a.1^2)-8*(x:ℂ)^2*a.1)*v.1 →
          η a v = (if side then 2 else -2)*v.1/a.2

end HarperSquare.ProveCircuit
