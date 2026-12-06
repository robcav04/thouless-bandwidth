import HarperSquare.ProveWalk.TraceLaurent
import HarperSquare.ProveWalk.GenericLevels

/-! Proposition 6.5, Step 2: the level pencil obtained by
multiplying the Laurent trace by (uz)^q. The outer polynomial variable
is z and its coefficient variable is u. -/
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
namespace HarperSquare.ProveWalk

abbrev LevelPolynomialRing := Polynomial (Polynomial ℂ)

def levelPolynomialStep (f : Flux) (j : ℕ) : Mat₂ LevelPolynomialRing :=
  !![C (X^2+1), C (X^2+C (omega f^j))*X;
     C (X^2+C ((omega f^j)⁻¹))*X, C (X^2+1)*X^2]

def clearedTracePolynomial (f : Flux) : LevelPolynomialRing :=
  (ringMatrix₂Product (levelPolynomialStep f) f.q).trace

def levelPolynomialEval (u z : ℂ) : LevelPolynomialRing →+* ℂ :=
  (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (Polynomial.evalRingHom u))

lemma levelPolynomialStep_eval (f : Flux) (j : ℕ) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    (levelPolynomialStep f j).map (levelPolynomialEval u z) =
      (u*z) • Frow f u z (-1) j := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [levelPolynomialStep,levelPolynomialEval,Frow,rowOver,Matrix.smul_apply] <;>
    field_simp [hu,hz] <;> ring

lemma ringMatrix₂Product_smul {R : Type*} [CommSemiring R]
    (c : R) (A : ℕ → Mat₂ R) (n : ℕ) :
    ringMatrix₂Product (fun j => c • A j) n = c^n • ringMatrix₂Product A n := by
  induction n with
  | zero => simp [ringMatrix₂Product]
  | succ n ih =>
    rw [ringMatrix₂Product,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_succ']
    rfl

lemma clearedTracePolynomial_eval (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    levelPolynomialEval u z (clearedTracePolynomial f) = (u*z)^f.q*D f u z := by
  have hm := ringMatrix₂Product_map (levelPolynomialEval u z) (levelPolynomialStep f) f.q
  have hs : (fun j => (levelPolynomialStep f j).map (levelPolynomialEval u z)) =
      (fun j => (u*z) • Frow f u z (-1) j) := by
    funext j
    exact levelPolynomialStep_eval f j u z hu hz
  rw [hs,ringMatrix₂Product_smul,ringMatrix₂Product_eq_ordered] at hm
  have ht := congrArg Matrix.trace hm
  simpa only [clearedTracePolynomial,D,transfer,Matrix.trace_fin_two,Matrix.map_apply,
    map_add,Matrix.smul_apply,smul_eq_mul,mul_add] using ht

lemma ringMatrix₂Product_const {R : Type*} [Semiring R] (A : Mat₂ R) (n : ℕ) :
    ringMatrix₂Product (fun _ => A) n = A^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ringMatrix₂Product,ih,pow_succ']

lemma levelPolynomialStep_zero (f : Flux) (j : ℕ) :
    (levelPolynomialStep f j).map (Polynomial.evalRingHom (0:Polynomial ℂ)) =
      Matrix.diagonal ![(X^2+1:Polynomial ℂ),0] := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [levelPolynomialStep]

lemma clearedTracePolynomial_constant (f : Flux) :
    (clearedTracePolynomial f).coeff 0 = (X^2+1:Polynomial ℂ)^f.q := by
  have hm := ringMatrix₂Product_map (Polynomial.evalRingHom (0:Polynomial ℂ))
    (levelPolynomialStep f) f.q
  have hs : (fun j => (levelPolynomialStep f j).map
      (Polynomial.evalRingHom (0:Polynomial ℂ))) =
      (fun _ : ℕ => Matrix.diagonal ![(X^2+1:Polynomial ℂ),0]) := by
    funext j
    exact levelPolynomialStep_zero f j
  rw [hs,ringMatrix₂Product_const,Matrix.diagonal_pow] at hm
  have ht := congrArg Matrix.trace hm
  simpa [clearedTracePolynomial,Matrix.trace_fin_two,Polynomial.coeff_zero_eq_eval_zero,
    f.q_pos.ne'] using ht

end HarperSquare.ProveWalk
