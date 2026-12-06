import HarperSquare.ProveWalk.LevelPolynomial

/-! Proposition 7.3 Step 1: the z-discriminant is taken
from the actual denominator-cleared level polynomial. Its z degree is
at most 2q and its constant term excludes all non-boundary zero fibres. -/
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
namespace HarperSquare.ProveWalk

lemma ringMatrix₂Product_degree_le {R : Type*} [CommRing R]
    (A : ℕ → Mat₂ (Polynomial R)) (d : ℕ) (hA : ∀ j i l, (A j i l).natDegree ≤ d)
    (n : ℕ) : ∀ i l, (ringMatrix₂Product A n i l).natDegree ≤ n*d := by
  induction n with
  | zero => intro i l; fin_cases i <;> fin_cases l <;> simp [ringMatrix₂Product]
  | succ n ih =>
    intro i l
    simp only [ringMatrix₂Product,Matrix.mul_apply,Fin.sum_univ_two]
    have hterm (j : Fin 2) : (A n i j*ringMatrix₂Product A n j l).natDegree ≤ (n+1)*d := by
      apply (Polynomial.natDegree_mul_le).trans
      have ha := hA n i j
      have hb := ih j l
      nlinarith
    exact Polynomial.natDegree_add_le_of_degree_le (hterm 0) (hterm 1)

lemma levelPolynomialStep_degree_le (f : Flux) (j : ℕ) :
    ∀ i l, (levelPolynomialStep f j i l).natDegree ≤ 2 := by
  have hCX (a : Polynomial ℂ) (n : ℕ) : (Polynomial.C a*Polynomial.X^n).natDegree ≤ n := by
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  intro i l
  fin_cases i <;> fin_cases l <;>
    simp only [levelPolynomialStep,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const]
  · simp
  · simpa only [pow_one] using! (hCX (X^2+C (omega f^j)) 1).trans (by norm_num : 1 ≤ 2)
  · simpa only [pow_one] using! (hCX (X^2+C ((omega f^j)⁻¹)) 1).trans (by norm_num : 1 ≤ 2)
  · exact hCX (X^2+1) 2

def affineLevelPolynomial (f : Flux) (x : ℝ) : Polynomial (Polynomial ℂ) :=
  clearedTracePolynomial f-C (C (4*x:ℂ)*X^f.q)*X^f.q

lemma affineLevelPolynomial_degree_le (f : Flux) (x : ℝ) :
    (affineLevelPolynomial f x).natDegree ≤ 2*f.q := by
  have htrace : (clearedTracePolynomial f).natDegree ≤ 2*f.q := by
    unfold clearedTracePolynomial
    rw [Matrix.trace_fin_two]
    apply Polynomial.natDegree_add_le_of_degree_le
    · simpa only [Nat.mul_comm] using ringMatrix₂Product_degree_le (levelPolynomialStep f) 2 (levelPolynomialStep_degree_le f) f.q 0 0
    · simpa only [Nat.mul_comm] using ringMatrix₂Product_degree_le (levelPolynomialStep f) 2 (levelPolynomialStep_degree_le f) f.q 1 1
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le htrace
  exact (Polynomial.natDegree_mul_le).trans (by
    rw [Polynomial.natDegree_C,Polynomial.natDegree_X_pow,zero_add]
    omega)

lemma affineLevelPolynomial_eval (f : Flux) (x : ℝ) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    levelPolynomialEval u z (affineLevelPolynomial f x) = (u*z)^f.q*(D f u z-(4*x:ℂ)) := by
  have hslope : levelPolynomialEval u z (C (C (4*x:ℂ)*X^f.q)*X^f.q) = (4*x:ℂ)*u^f.q*z^f.q := by
    simp [levelPolynomialEval]
  change levelPolynomialEval u z (clearedTracePolynomial f-C (C (4*x:ℂ)*X^f.q)*X^f.q) = _
  rw [map_sub,clearedTracePolynomial_eval f u z hu hz,hslope,mul_pow]
  ring

lemma affineLevelPolynomial_constant (f : Flux) (x : ℝ) :
    (affineLevelPolynomial f x).coeff 0 = (X^2+1:Polynomial ℂ)^f.q := by
  simp only [affineLevelPolynomial,coeff_sub,clearedTracePolynomial_constant,coeff_C_mul]
  simp [f.q_pos.ne',f.q_pos.ne]

lemma affineLevelPolynomial_fibre_ne_zero (f : Flux) (x : ℝ) (u : ℂ) (hu : u^2+1 ≠ 0) :
    (affineLevelPolynomial f x).map (Polynomial.evalRingHom u) ≠ 0 := by
  have hcoeff : ((affineLevelPolynomial f x).map (Polynomial.evalRingHom u)).coeff 0 = (u^2+1)^f.q := by
    rw [coeff_map,affineLevelPolynomial_constant]
    simp
  intro he
  have hh := congrArg (fun P : Polynomial ℂ => P.coeff 0) he
  rw [hcoeff,coeff_zero] at hh
  exact pow_ne_zero f.q hu hh

end HarperSquare.ProveWalk
