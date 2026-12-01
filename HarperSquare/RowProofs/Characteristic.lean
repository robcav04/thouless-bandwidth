import HarperSquare.RowProofs.Algebra
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

noncomputable section
open Matrix Polynomial
namespace HarperSquare.RowProofs

def orderedP (A : ℕ → Mat₂ (Polynomial ℂ)) : ℕ → Mat₂ (Polynomial ℂ)
  | 0 => 1
  | n+1 => A n*orderedP A n

def polynomialRow (f : Flux) (u Y : ℂ) (j : ℕ) : Mat₂ (Polynomial ℂ) :=
  !![C (r u), C (u-omega f^j*Y/u)*X;
    C (u-(omega f^j*Y)⁻¹/u)*X, C (r u)*X^2]

theorem polynomialRow_degree (f : Flux) (u Y : ℂ) (j : ℕ) (i l : Fin 2) :
    (polynomialRow f u Y j i l).natDegree ≤ 2 := by
  fin_cases i <;> fin_cases l <;>
    simp only [polynomialRow,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · simp
  · exact Polynomial.natDegree_mul_le.trans (by simp)
  · exact Polynomial.natDegree_mul_le.trans (by simp)
  · exact Polynomial.natDegree_mul_le.trans (by simp)

theorem orderedP_degree (A : ℕ → Mat₂ (Polynomial ℂ))
    (hA : ∀ n i j, (A n i j).natDegree ≤ 2) (n : ℕ) (i j : Fin 2) :
    (orderedP A n i j).natDegree ≤ 2*n := by
  induction n generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [orderedP]
  | succ n ih =>
    simp only [orderedP,Matrix.mul_apply,Fin.sum_univ_two]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hA n i 0) (ih 0 j))).trans (by omega)
    · exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hA n i 1) (ih 1 j))).trans (by omega)

theorem orderedP_top (A : ℕ → Mat₂ (Polynomial ℂ))
    (hA : ∀ n i j, (A n i j).natDegree ≤ 2) (n : ℕ) :
    (fun i j => (orderedP A n i j).coeff (2*n)) =
      ordered (fun k => (A k).map (fun p : Polynomial ℂ => p.coeff 2)) n := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [orderedP,ordered]
  | succ n ih =>
    ext i j
    simp only [orderedP,ordered,Matrix.mul_apply,Fin.sum_univ_two,Polynomial.coeff_add,
      Matrix.map_apply]
    rw [show 2*(n+1)=2+2*n by omega,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (hA n i 0) (orderedP_degree A hA n 0 j),
      Polynomial.coeff_mul_add_eq_of_natDegree_le (hA n i 1) (orderedP_degree A hA n 1 j)]
    rw [congrFun (congrFun ih 0) j,congrFun (congrFun ih 1) j]

theorem polynomialRow_top (f : Flux) (u Y : ℂ) (j : ℕ) :
    (fun i l => (polynomialRow f u Y j i l).coeff 2) = Matrix.diagonal ![0,r u] := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [polynomialRow]

theorem constant_diagonal_ordered (c : ℂ) (n : ℕ) :
    ordered (fun _ => Matrix.diagonal ![0,c]) (n+1) = Matrix.diagonal ![0,c^(n+1)] := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    rw [ordered,ih,Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ,mul_comm]

def clearedTracePolynomial (f : Flux) (u : ℂ) : Polynomial ℂ :=
  (orderedP (polynomialRow f u (-1)) f.q).trace

theorem clearedTracePolynomial_degree (f : Flux) (u : ℂ) :
    (clearedTracePolynomial f u).natDegree ≤ 2*f.q := by
  simp only [clearedTracePolynomial,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (orderedP_degree _ (polynomialRow_degree f u (-1)) _ _ _)
      (orderedP_degree _ (polynomialRow_degree f u (-1)) _ _ _))

theorem clearedTracePolynomial_top (f : Flux) (u : ℂ) :
    (clearedTracePolynomial f u).coeff (2*f.q) = (r u)^f.q := by
  have ht := orderedP_top (polynomialRow f u (-1)) (polynomialRow_degree f u (-1)) f.q
  have hrows : (fun k => (polynomialRow f u (-1) k).map (fun p : Polynomial ℂ => p.coeff 2)) =
      (fun _ => Matrix.diagonal ![0,r u]) := by
    funext k
    exact polynomialRow_top f u (-1) k
  rw [hrows] at ht
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt f.q_pos)
  rw [hn,constant_diagonal_ordered] at ht
  have h0 := congrFun (congrFun ht 0) 0
  have h1 := congrFun (congrFun ht 1) 1
  simp only [clearedTracePolynomial,Matrix.trace,Matrix.diag,Fin.sum_univ_two,Polynomial.coeff_add,hn]
  rw [h0,h1]
  simp

theorem polynomialRow_eval (f : Flux) (u Y z : ℂ) (hz : z ≠ 0) (j : ℕ) :
    (polynomialRow f u Y j).map (Polynomial.evalRingHom z) = z • Frow f u z Y j := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [polynomialRow,Frow,rowOver,r,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv] <;>
    field_simp [hz] <;> ring

theorem orderedP_eval (f : Flux) (u Y z : ℂ) (hz : z ≠ 0) (n : ℕ) :
    (orderedP (polynomialRow f u Y) n).map (Polynomial.evalRingHom z) =
      z^n • ordered (Frow f u z Y) n := by
  induction n with
  | zero => ext i j; by_cases h : i=j <;> simp [orderedP,ordered,Matrix.one_apply,h]
  | succ n ih =>
    change (Polynomial.evalRingHom z).mapMatrix
      (polynomialRow f u Y n*orderedP (polynomialRow f u Y) n) = _
    rw [map_mul]
    change (polynomialRow f u Y n).map (Polynomial.evalRingHom z)*
      (orderedP (polynomialRow f u Y) n).map (Polynomial.evalRingHom z) = _
    rw [polynomialRow_eval f u Y z hz,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [ordered,pow_succ,mul_comm]

theorem clearedTracePolynomial_eval (f : Flux) (u z : ℂ) (hz : z ≠ 0) :
    (clearedTracePolynomial f u).eval z=z^f.q*D f u z := by
  have he := congrArg Matrix.trace (orderedP_eval f u (-1) z hz f.q)
  simpa [clearedTracePolynomial,Matrix.trace,Matrix.diag,Fin.sum_univ_two,D,transfer,
    Matrix.smul_apply,smul_eq_mul,mul_add] using he

def chambersPolynomial (f : Flux) (u level : ℂ) : Polynomial ℂ :=
  C ((r u)^f.q)⁻¹*(clearedTracePolynomial f u-C level*X^f.q)

theorem chambersPolynomial_degree (f : Flux) (u level : ℂ) :
    (chambersPolynomial f u level).natDegree ≤ 2*f.q := by
  unfold chambersPolynomial
  apply Polynomial.natDegree_mul_le.trans
  simp only [Polynomial.natDegree_C,zero_add]
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (clearedTracePolynomial_degree f u)
      (Polynomial.natDegree_mul_le.trans (by simp; omega)))

theorem chambersPolynomial_top (f : Flux) (u level : ℂ) (hr : r u ≠ 0) :
    (chambersPolynomial f u level).coeff (2*f.q)=1 := by
  have hq : 2*f.q ≠ f.q := by have hpos := f.q_pos; omega
  simp [chambersPolynomial,Polynomial.coeff_C_mul,Polynomial.coeff_sub,
    clearedTracePolynomial_top,Polynomial.coeff_C_mul,hq,pow_ne_zero f.q hr]

theorem chambersPolynomial_monic (f : Flux) (u level : ℂ) (hr : r u ≠ 0) :
    (chambersPolynomial f u level).Monic ∧
      (chambersPolynomial f u level).natDegree=2*f.q := by
  have ht := chambersPolynomial_top f u level hr
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _
    (chambersPolynomial_degree f u level) ht,
    le_antisymm (chambersPolynomial_degree f u level)
      (Polynomial.le_natDegree_of_ne_zero (by rw [ht]; exact one_ne_zero))⟩

theorem chambersPolynomial_eval (f : Flux) (u level z : ℂ) (hz : z ≠ 0) :
    (chambersPolynomial f u level).eval z=(z/r u)^f.q*(D f u z-level) := by
  simp only [chambersPolynomial,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,
    Polynomial.eval_pow,Polynomial.eval_X,clearedTracePolynomial_eval f u z hz]
  simp only [div_pow,div_eq_mul_inv]
  ring

end HarperSquare.RowProofs
