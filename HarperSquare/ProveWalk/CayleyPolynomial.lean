import HarperSquare.ProveWalk.LevelPolynomial
import HarperSquare.ProveWalk.ComplexRapidity
import Mathlib.Analysis.Analytic.Polynomial

/-! Proposition 6.5, Step 2: clear the Cayley-coordinate
denominators before continuing the level equation across the real stops.
The inner polynomial variable is w and the outer variable is z. -/
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
namespace HarperSquare.ProveWalk

def cayleyPolynomialStep (f : Flux) (j : ℕ) : Mat₂ LevelPolynomialRing :=
  !![C (4*C Complex.I*X), C (C Complex.I*((1+X)^2-C (omega f^j)*(1-X)^2))*X;
    C (C Complex.I*((1+X)^2-C ((omega f^j)⁻¹)*(1-X)^2))*X,
    C (4*C Complex.I*X)*X^2]

def cayleyTracePolynomial (f : Flux) : LevelPolynomialRing :=
  (ringMatrix₂Product (cayleyPolynomialStep f) f.q).trace

lemma bivariate_polynomial_analytic (P : LevelPolynomialRing) (a b : ℂ → ℂ) (w : ℂ)
    (ha : AnalyticAt ℂ a w) (hb : AnalyticAt ℂ b w) :
    AnalyticAt ℂ (fun s => levelPolynomialEval (a s) (b s) P) w := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [map_add,Pi.add_apply] using! hP.add hQ
  | monomial n p =>
    have hp : AnalyticAt ℂ (fun s => p.eval (a s)) w := by
      simpa only [Polynomial.coe_aeval_eq_eval] using! ha.aeval_polynomial p
    simpa only [levelPolynomialEval,RingHom.comp_apply,Polynomial.coe_mapRingHom,
      Polynomial.coe_evalRingHom,Polynomial.map_monomial,Polynomial.eval_monomial,
      Pi.mul_apply,Pi.pow_apply] using! hp.mul (hb.pow n)

lemma cayleyPolynomialStep_eval (f : Flux) (j : ℕ) (v z : ℂ)
    (hv : v ≠ 1) (hvm : v ≠ -1) (hz : z ≠ 0) :
    (cayleyPolynomialStep f j).map (levelPolynomialEval v z) =
      (z*(1-v^2)) • Frow f (control v) z (-1) j := by
  have hminus : 1-v ≠ 0 := sub_ne_zero.mpr hv.symm
  have hplus : 1+v ≠ 0 := by intro he; apply hvm; linear_combination he
  ext i k : 1
  fin_cases i <;> fin_cases k <;>
    simp [cayleyPolynomialStep,levelPolynomialEval,Frow,rowOver,control,
      Matrix.smul_apply,Complex.inv_I] <;>
    field_simp [hminus,hplus,hz] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

lemma cayleyTracePolynomial_eval (f : Flux) (v z : ℂ)
    (hv : v ≠ 1) (hvm : v ≠ -1) (hz : z ≠ 0) :
    levelPolynomialEval v z (cayleyTracePolynomial f) =
      (z*(1-v^2))^f.q*D f (control v) z := by
  have hm := ringMatrix₂Product_map (levelPolynomialEval v z) (cayleyPolynomialStep f) f.q
  have hs : (fun j => (cayleyPolynomialStep f j).map (levelPolynomialEval v z)) =
      (fun j => (z*(1-v^2)) • Frow f (control v) z (-1) j) := by
    funext j
    exact cayleyPolynomialStep_eval f j v z hv hvm hz
  rw [hs,ringMatrix₂Product_smul,ringMatrix₂Product_eq_ordered] at hm
  have ht := congrArg Matrix.trace hm
  simpa only [cayleyTracePolynomial,D,transfer,Matrix.trace_fin_two,Matrix.map_apply,
    map_add,Matrix.smul_apply,smul_eq_mul,mul_add] using ht

lemma cayleyPolynomialStep_zero (f : Flux) (j : ℕ) :
    (cayleyPolynomialStep f j).map (Polynomial.evalRingHom (0:Polynomial ℂ)) =
      Matrix.diagonal ![(4*C Complex.I*X:Polynomial ℂ),0] := by
  ext i k : 1
  fin_cases i <;> fin_cases k <;> simp [cayleyPolynomialStep]

lemma cayleyTracePolynomial_constant (f : Flux) :
    (cayleyTracePolynomial f).coeff 0 = (4*C Complex.I*X:Polynomial ℂ)^f.q := by
  have hm := ringMatrix₂Product_map (Polynomial.evalRingHom (0:Polynomial ℂ))
    (cayleyPolynomialStep f) f.q
  have hs : (fun j => (cayleyPolynomialStep f j).map
      (Polynomial.evalRingHom (0:Polynomial ℂ))) =
      (fun _ : ℕ => Matrix.diagonal ![(4*C Complex.I*X:Polynomial ℂ),0]) := by
    funext j
    exact cayleyPolynomialStep_zero f j
  rw [hs,ringMatrix₂Product_const,Matrix.diagonal_pow] at hm
  have ht := congrArg Matrix.trace hm
  simpa [cayleyTracePolynomial,Matrix.trace_fin_two,Polynomial.coeff_zero_eq_eval_zero,
    f.q_pos.ne'] using ht

lemma levelPolynomialEval_zero (v : ℂ) (P : LevelPolynomialRing) :
    levelPolynomialEval v 0 P = (P.coeff 0).eval v := by
  change (P.map (Polynomial.evalRingHom v)).eval 0 = _
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map]
  rfl

end HarperSquare.ProveWalk
