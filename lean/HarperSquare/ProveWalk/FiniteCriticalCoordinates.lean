import HarperSquare.ProveWalk.GenericLevels
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable

/-! Proposition 7.3 Step 1: a simple full-degree physical
specialization makes the z-discriminant nonzero. A resultant Bezout
certificate then leaves finitely many critical affine coordinates. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk

lemma finite_critical_points_of_simple_specialization (P : Polynomial (Polynomial ℂ))
    (N : ℕ) (hN : 0 < N) (hdeg : P.natDegree ≤ N) (a : ℂ)
    (hadegree : (P.map (Polynomial.evalRingHom a)).natDegree = N)
    (hasimple : (P.map (Polynomial.evalRingHom a)).Separable) :
    Set.Finite {p : ℂ × ℂ | (P.map (Polynomial.evalRingHom p.1)).eval p.2 = 0 ∧
      (P.derivative.map (Polynomial.evalRingHom p.1)).eval p.2 = 0 ∧
      P.map (Polynomial.evalRingHom p.1) ≠ 0} := by
  let d : Polynomial ℂ := P.resultant P.derivative N (N-1)
  have hDdeg : P.derivative.natDegree ≤ N-1 :=
    P.natDegree_derivative_le.trans (Nat.sub_le_sub_right hdeg 1)
  have hda : d.eval a ≠ 0 := by
    have hres := Polynomial.resultant_ne_zero (P.map (Polynomial.evalRingHom a))
      (P.map (Polynomial.evalRingHom a)).derivative hasimple
    rw [Polynomial.natDegree_derivative,hadegree] at hres
    have he := Polynomial.resultant_map_map P P.derivative N (N-1) (Polynomial.evalRingHom a)
    rw [← Polynomial.derivative_map] at he
    change (P.map (Polynomial.evalRingHom a)).resultant
      (P.map (Polynomial.evalRingHom a)).derivative N (N-1) = d.eval a at he
    rw [← he]
    exact hres
  have hd : d ≠ 0 := by
    intro he
    apply hda
    rw [he,Polynomial.eval_zero]
  obtain ⟨A,B,hA,hB,hcert⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant P P.derivative
    hdeg hDdeg (Or.inl hN.ne')
  have hc : B*P.derivative+A*P = Polynomial.C d := by
    dsimp [d]
    linear_combination hcert
  have hfinite := finite_common_zeros_of_certificate P.derivative P B A d hd hc
  apply hfinite.subset
  intro p hp
  exact ⟨hp.2.1,hp.1,hp.2.2⟩

end HarperSquare.ProveWalk
