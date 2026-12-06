import HarperSquare.ProveEdges.EnergyRootCharts
import Mathlib.Algebra.Ring.GeomSum

noncomputable section
open scoped ComplexConjugate
open Polynomial Finset
namespace HarperSquare.ProveEdges

def polynomialDividedEval (p : ℂ[X]) (w v : ℂ) : ℂ :=
  p.sum (fun n a => a*∑ k ∈ range n, w^k*v^(n-1-k))

lemma polynomialDividedEval_mul (p : ℂ[X]) (w v : ℂ) :
    polynomialDividedEval p w v*(w-v) = p.eval w-p.eval v := by
  classical
  simp only [polynomialDividedEval, Polynomial.sum, Finset.sum_mul,
    Polynomial.eval_eq_sum, Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_assoc, geom_sum₂_mul]
  ring

lemma polynomialDividedEval_diag (p : ℂ[X]) (w : ℂ) :
    polynomialDividedEval p w w = p.derivative.eval w := by
  classical
  rw [Polynomial.derivative_eval]
  unfold polynomialDividedEval Polynomial.sum
  apply Finset.sum_congr rfl
  intro n _
  have hh : (∑ k ∈ range n, w^k*w^(n-1-k)) = (n:ℂ)*w^(n-1) := by
    calc
      _ = ∑ _k ∈ range n, w^(n-1) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← pow_add]
        congr 1
        have := Finset.mem_range.mp hk
        omega
      _ = _ := by simp
  dsimp only
  rw [hh]
  ring

lemma real_polynomial_conj_eval (p : ℝ[X]) (w : ℂ) :
    (p.map Complex.ofRealHom).eval (conj w) = conj ((p.map Complex.ofRealHom).eval w) := by
  classical
  simp [Polynomial.eval_eq_sum, Polynomial.sum, map_sum, map_mul, map_pow]

def polynomialImSlope (p : ℝ[X]) (w : ℂ) : ℝ :=
  (polynomialDividedEval (p.map Complex.ofRealHom) w (conj w)).re

lemma polynomialImSlope_continuous (p : ℝ[X]) : Continuous (polynomialImSlope p) := by
  classical
  unfold polynomialImSlope polynomialDividedEval Polynomial.sum
  fun_prop

lemma polynomialImSlope_real (p : ℝ[X]) (E : ℝ) :
    polynomialImSlope p (E:ℂ) = p.derivative.eval E := by
  unfold polynomialImSlope
  rw [Complex.conj_ofReal, polynomialDividedEval_diag, derivative_map]
  have hr : (p.derivative.map Complex.ofRealHom).eval (E:ℂ) = ((p.derivative.eval E:ℝ):ℂ) :=
    Polynomial.eval_map_apply Complex.ofRealHom E
  rw [hr, Complex.ofReal_re]

/-- The imaginary displacement of a root has the sign of P'(E).
This divided difference makes the boundary-root step of 2.3 explicit. -/
lemma polynomial_im_eq_slope (p : ℝ[X]) (w : ℂ) :
    ((p.map Complex.ofRealHom).eval w).im = w.im*polynomialImSlope p w := by
  have hh := congrArg Complex.im (polynomialDividedEval_mul (p.map Complex.ofRealHom) w (conj w))
  rw [real_polynomial_conj_eval] at hh
  simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.conj_re,
    Complex.conj_im, sub_self, mul_zero, add_zero] at hh
  dsimp [polynomialImSlope]
  nlinarith only [hh]

end HarperSquare.ProveEdges
