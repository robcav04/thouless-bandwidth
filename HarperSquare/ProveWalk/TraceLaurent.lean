import HarperSquare.ProveWalk.LaurentContinuation

/-! Laurent coordinates for the continuation in Proposition 6.1.
The order is u, eta, z, so the finite-root argument in z comes first. -/
set_option autoImplicit false
noncomputable section
open scoped LaurentPolynomial
open Polynomial Matrix
namespace HarperSquare.ProveWalk

def laurentVariableUnit (R : Type*) [CommRing R] : (LaurentPolynomial R)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; norm_num
  inv_val := by rw [← LaurentPolynomial.T_add]; norm_num

abbrev TraceLaurentU := LaurentPolynomial ℂ
abbrev TraceLaurentUE := LaurentPolynomial TraceLaurentU
abbrev TraceLaurent := LaurentPolynomial TraceLaurentUE

def traceLaurentU : TraceLaurentˣ :=
  Units.map (LaurentPolynomial.C (R := TraceLaurentUE)).toMonoidHom
    (Units.map (LaurentPolynomial.C (R := TraceLaurentU)).toMonoidHom (laurentVariableUnit ℂ))
def traceLaurentEta : TraceLaurentˣ :=
  Units.map (LaurentPolynomial.C (R := TraceLaurentUE)).toMonoidHom
    (laurentVariableUnit TraceLaurentU)
def traceLaurentZ : TraceLaurentˣ := laurentVariableUnit TraceLaurentUE
def traceLaurentConstant : ℂ →+* TraceLaurent :=
  LaurentPolynomial.C.comp (LaurentPolynomial.C.comp LaurentPolynomial.C)

def traceLaurentEval (u η z : ℂˣ) : TraceLaurent →+* ℂ :=
  LaurentPolynomial.eval₂
    (LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) u) η) z

@[simp] lemma traceLaurentEval_u (u η z : ℂˣ) :
    traceLaurentEval u η z (traceLaurentU : TraceLaurent) = (u:ℂ) := by
  simp [traceLaurentEval,traceLaurentU,laurentVariableUnit,LaurentPolynomial.eval₂_C,
    LaurentPolynomial.eval₂_T]

@[simp] lemma traceLaurentEval_eta (u η z : ℂˣ) :
    traceLaurentEval u η z (traceLaurentEta : TraceLaurent) = (η:ℂ) := by
  simp [traceLaurentEval,traceLaurentEta,laurentVariableUnit,LaurentPolynomial.eval₂_C,
    LaurentPolynomial.eval₂_T]

@[simp] lemma traceLaurentEval_z (u η z : ℂˣ) :
    traceLaurentEval u η z (traceLaurentZ : TraceLaurent) = (z:ℂ) := by
  simp [traceLaurentEval,traceLaurentZ,laurentVariableUnit,LaurentPolynomial.eval₂_T]

@[simp] lemma traceLaurentEval_constant (u η z : ℂˣ) (c : ℂ) :
    traceLaurentEval u η z (traceLaurentConstant c) = c := by
  simp [traceLaurentEval,traceLaurentConstant,LaurentPolynomial.eval₂_C]

/-- Ordered products need only a semiring; the printed Laurent argument
uses them before specializing to the complex field. -/
def ringMatrix₂Product {R : Type*} [Semiring R] (A : ℕ → Mat₂ R) : ℕ → Mat₂ R
  | 0 => 1
  | n+1 => A n*ringMatrix₂Product A n

lemma ringMatrix₂Product_map {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (A : ℕ → Mat₂ R) (n : ℕ) :
    (ringMatrix₂Product A n).map φ = ringMatrix₂Product (fun j => (A j).map φ) n := by
  induction n with
  | zero => simp [ringMatrix₂Product]
  | succ n ih => simp only [ringMatrix₂Product,Matrix.map_mul,ih]

lemma ringMatrix₂Product_eq_ordered {F : Type*} [Field F] (A : ℕ → Mat₂ F) (n : ℕ) :
    ringMatrix₂Product A n = ordered A n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ringMatrix₂Product,ordered,ih]

end HarperSquare.ProveWalk
