import HarperSquare.StopProofs.TickAlgebra
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! §3.1: the exponential tick, its involutive swaps, and det exp = exp tr.
The spectral calculation below supplies the general matrix-exponential fact
used in the printed traceless-swap argument; it does not use a pulse frame. -/
noncomputable section
open Matrix
namespace HarperSquare.WalkSteps

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma hermitian_exp_smul (A : Matrix n n ℂ) (hA : A.IsHermitian) (c : ℂ) :
    NormedSpace.exp (c • A) =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun j => Complex.exp (c * (hA.eigenvalues j : ℂ))) *
        star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  have he : c • A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun j => c * (hA.eigenvalues j : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
    have hs := hA.spectral_theorem
    change A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun j => (hA.eigenvalues j : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) at hs
    calc
      _ = c • ((hA.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun j => (hA.eigenvalues j : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix n n ℂ)) := congrArg (fun B => c • B) hs
      _ = _ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
        rfl
  rw [he]
  have hx := Matrix.exp_conj (hA.eigenvectorUnitary : Matrix n n ℂ)
    (diagonal (fun j => c * (hA.eigenvalues j : ℂ))) Unitary.isUnit_coe
  have hi : (hA.eigenvectorUnitary : Matrix n n ℂ)⁻¹ =
      star (hA.eigenvectorUnitary : Matrix n n ℂ) :=
    Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self hA.eigenvectorUnitary)
  simpa only [hi, Matrix.exp_diagonal,
    Pi.exp_def, ← Complex.exp_eq_exp_ℂ] using hx

/-- The determinant/trace exponential formula needed in §3.1. -/
lemma det_exp_smul_hermitian (A : Matrix n n ℂ) (hA : A.IsHermitian) (c : ℂ) :
    (NormedSpace.exp (c • A)).det = Complex.exp (c * A.trace) := by
  rw [hermitian_exp_smul A hA c, det_mul, det_mul]
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hu : (hA.eigenvectorUnitary : Matrix n n ℂ).det *
      (star (hA.eigenvectorUnitary : Matrix n n ℂ)).det = 1 := by
    rw [← det_mul, hU, det_one]
  rw [mul_right_comm, hu, one_mul, det_diagonal,
    hA.trace_eq_sum_eigenvalues, Finset.mul_sum, Complex.exp_sum]
  rfl

/-- Expansion of exp(iaS) when S is a Hermitian involution (§3.1). -/
lemma exp_involution (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hAA : A * A = 1) (a : ℝ) :
    NormedSpace.exp (((a : ℂ)*Complex.I) • A) =
      (Real.cos a : ℂ) • (1 : Matrix n n ℂ) +
        ((Real.sin a : ℂ)*Complex.I) • A := by
  let T := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star hA.eigenvectorUnitary)
  have hdiag : T A = diagonal (fun j => (hA.eigenvalues j : ℂ)) :=
    hA.conjStarAlgAut_star_eigenvectorUnitary
  have hv (j : n) : (hA.eigenvalues j : ℂ) = 1 ∨ (hA.eigenvalues j : ℂ) = -1 := by
    have h := congrArg T hAA
    rw [map_mul, map_one, hdiag, diagonal_mul_diagonal] at h
    have hj := congrFun (congrFun h j) j
    simp only [diagonal_apply_eq, one_apply_eq] at hj
    exact (sq_eq_one_iff).mp (by simpa only [pow_two] using hj)
  have he (j : n) : Complex.exp ((a:ℂ)*Complex.I*(hA.eigenvalues j:ℂ)) =
      (Real.cos a:ℂ)+(Real.sin a:ℂ)*Complex.I*(hA.eigenvalues j:ℂ) := by
    rcases hv j with hj | hj <;> rw [hj]
    · simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    · rw [show (a:ℂ)*Complex.I*(-1)=(-a:ℂ)*Complex.I by ring,
        Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hermitian_exp_smul A hA]
  simp_rw [he]
  rw [show diagonal (fun j => (Real.cos a:ℂ)+(Real.sin a:ℂ)*Complex.I*
      (hA.eigenvalues j:ℂ)) =
      (Real.cos a:ℂ) • (1 : Matrix n n ℂ) +
        ((Real.sin a:ℂ)*Complex.I) • diagonal (fun j => (hA.eigenvalues j:ℂ)) by
    ext i j
    by_cases hij : i=j <;> simp [diagonal_apply, Matrix.one_apply, hij]]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one]
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [hU]
  have hs := hA.spectral_theorem
  change A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun j => (hA.eigenvalues j : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix n n ℂ) at hs
  rw [← hs]

lemma swap_trace (f : Flux) (A : Block f) : (swap f A).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, swap]

lemma pulse_exponential (f : Flux) (A : Block f) (k : ℝ)
    (hA : A.conjTranspose * A = 1) :
    NormedSpace.exp ((((k/2:ℝ):ℂ)*Complex.I) • swap f A) = pulse f A k := by
  exact exp_involution (swap f A) (StopProofs.swap_hermitian f A)
    (StopProofs.swap_square f A (mul_eq_one_comm.mp hA) hA) (k/2)

/-- §3.1: each pulse has determinant one because its swap is traceless. -/
lemma pulse_det_trace (f : Flux) (A : Block f) (k : ℝ)
    (hA : A.conjTranspose * A = 1) : (pulse f A k).det = 1 := by
  rw [← pulse_exponential f A k hA,
    det_exp_smul_hermitian _ (StopProofs.swap_hermitian f A), swap_trace,
    mul_zero, Complex.exp_zero]

end HarperSquare.WalkSteps
