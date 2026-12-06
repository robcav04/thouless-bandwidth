import HarperSquare.ProveSite.Hops
import HarperSquare.EnergyOperator

/-! Proposition 2.1: the whole-period Cayley--Hamilton identity on formal
amplitudes restricts to the actual bounded Hilbert-space operators. The
coordinate inclusion intertwines sums, products, and polynomial evaluation. -/
noncomputable section
open Polynomial
namespace HarperSquare.ProveSite

abbrev LatticeOperator := LatticeState →L[ℂ] LatticeState

def Realizes (A : LatticeOperator) (B : Module.End ℂ Amplitudes) : Prop :=
  ∀ ψ : LatticeState, ∀ s, A ψ s = B (fun x => ψ x) s

theorem realizes_one : Realizes 1 1 := by intro ψ s; rfl

theorem realizes_add {A C : LatticeOperator} {B D : Module.End ℂ Amplitudes}
    (hA : Realizes A B) (hC : Realizes C D) : Realizes (A+C) (B+D) := by
  intro ψ s
  change A ψ s + C ψ s = B (fun x => ψ x) s + D (fun x => ψ x) s
  rw [hA, hC]

theorem realizes_mul {A C : LatticeOperator} {B D : Module.End ℂ Amplitudes}
    (hA : Realizes A B) (hC : Realizes C D) : Realizes (A*C) (B*D) := by
  intro ψ s
  change A (C ψ) s = B (D (fun x => ψ x)) s
  rw [hA]
  exact congrArg (fun v : Amplitudes => B v s) (funext (hC ψ))

theorem realizes_pow {A : LatticeOperator} {B : Module.End ℂ Amplitudes}
    (h : Realizes A B) (n : ℕ) : Realizes (A^n) (B^n) := by
  induction n with
  | zero => simpa only [pow_zero] using realizes_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact realizes_mul ih h

theorem realizes_scalar (c : ℝ) :
    Realizes (algebraMap ℝ LatticeOperator c) (algebraMap ℝ (Module.End ℂ Amplitudes) c) := by
  intro ψ s
  simp [Algebra.algebraMap_eq_smul_one]

theorem realizes_polynomial {A : LatticeOperator} {B : Module.End ℂ Amplitudes}
    (h : Realizes A B) (p : ℝ[X]) : Realizes (Polynomial.aeval A p) (Polynomial.aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact realizes_add hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact realizes_mul (realizes_scalar c) (realizes_pow h n)

theorem realizes_ext {A C : LatticeOperator} {B : Module.End ℂ Amplitudes}
    (hA : Realizes A B) (hC : Realizes C B) : A = C := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply lp.ext
  funext s
  exact (hA ψ s).trans (hC ψ s).symm

theorem bounded_chambers (f : Flux) (H U V : LatticeOperator)
    (hH : Realizes H (squareHarper f)) (hU : Realizes U east)
    (hW : Realizes U.adjoint west) (hV : Realizes V (north f))
    (hS : Realizes V.adjoint (south f)) :
    Polynomial.aeval H (P f) = U^f.q + U.adjoint^f.q + V^f.q + V.adjoint^f.q := by
  have hP := realizes_polynomial hH (P f)
  rw [energy_operator_chambers f] at hP
  exact realizes_ext hP (realizes_add (realizes_add
    (realizes_add (realizes_pow hU f.q) (realizes_pow hW f.q))
    (realizes_pow hV f.q)) (realizes_pow hS f.q))

end HarperSquare.ProveSite
