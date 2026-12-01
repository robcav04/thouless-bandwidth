import HarperSquare.Core
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Proposition 5.1, Step 2: each entry of each cleared transfer matrix
is a finite sum of integer powers. Matrix multiplication and the trace
preserve that property. The formal ring records precisely this expansion. -/
noncomputable section
open Matrix
namespace HarperSquare.ProveSite

abbrev TraceLaurent := AddMonoidAlgebra ℂ (ℤ × ℤ)

def traceCharacter (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    Multiplicative (ℤ × ℤ) →* ℂ where
  toFun n := u ^ n.toAdd.1 * z ^ n.toAdd.2
  map_one' := by simp
  map_mul' a b := by
    change u ^ (a.toAdd.1 + b.toAdd.1) * z ^ (a.toAdd.2 + b.toAdd.2) = _
    rw [zpow_add₀ hu, zpow_add₀ hz]
    ring

def traceEvaluation (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    TraceLaurent →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (ℤ × ℤ) (traceCharacter u z hu hz)

def traceMonomial (i j : ℤ) : TraceLaurent :=
  AddMonoidAlgebra.single (i,j) 1

@[simp] theorem traceEvaluation_single (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (n : ℤ × ℤ) (c : ℂ) :
    traceEvaluation u z hu hz (AddMonoidAlgebra.single n c) = c*u^n.1*z^n.2 := by
  simp [traceEvaluation, traceCharacter, mul_assoc]

@[simp] theorem traceEvaluation_monomial (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (i j : ℤ) :
    traceEvaluation u z hu hz (traceMonomial i j) = u^i*z^j := by
  simp [traceEvaluation, traceMonomial, traceCharacter]

def formalTraceRow (f : Flux) (j : ℕ) : Mat₂ TraceLaurent :=
  let a := traceMonomial 1 0
  let b := traceMonomial (-1) 0
  let c := traceMonomial 0 1
  let d := traceMonomial 0 (-1)
  !![(a+b)*d, a + algebraMap ℂ TraceLaurent (omega f^j)*b;
    a + algebraMap ℂ TraceLaurent ((omega f^j)⁻¹)*b, (a+b)*c]

theorem formalTraceRow_evaluation (f : Flux) (j : ℕ) (u z : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0) :
    (formalTraceRow f j).map (traceEvaluation u z hu hz) = Frow f u z (-1) j := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [formalTraceRow, Frow, rowOver, div_eq_mul_inv]

def formalTraceProduct (f : Flux) : ℕ → Mat₂ TraceLaurent
  | 0 => 1
  | n+1 => formalTraceRow f n * formalTraceProduct f n

theorem formalTraceProduct_evaluation (f : Flux) (n : ℕ) (u z : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0) :
    (formalTraceProduct f n).map (traceEvaluation u z hu hz) =
      ordered (Frow f u z (-1)) n := by
  induction n with
  | zero => simp [formalTraceProduct, ordered]
  | succ n ih =>
    simp only [formalTraceProduct, ordered, Matrix.map_mul,
      formalTraceRow_evaluation, ih]

theorem period_trace_expansion (f : Flux) :
    ∃ a : (ℤ × ℤ) →₀ ℂ, ∀ u z : ℂ, u ≠ 0 → z ≠ 0 →
      D f u z = a.sum (fun n c => c*u^n.1*z^n.2) := by
  let a := (formalTraceProduct f f.q).trace
  refine ⟨a.coeff, ?_⟩
  intro u z hu hz
  have h := congrArg Matrix.trace (formalTraceProduct_evaluation f f.q u z hu hz)
  have heval : traceEvaluation u z hu hz a = D f u z := by
    simpa only [a, D, transfer, Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum] using h
  rw [← heval]
  simp only [traceEvaluation, AddMonoidAlgebra.lift_apply', traceCharacter,
    Algebra.algebraMap_self, RingHom.id_apply, mul_assoc]
  rfl

end HarperSquare.ProveSite
