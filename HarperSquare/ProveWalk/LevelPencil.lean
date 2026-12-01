import HarperSquare.ProveWalk.LevelPolynomial
import Mathlib.RingTheory.Coprime.Lemmas

/-! Proposition 6.5, Step 2: coprimality of the actual
polynomial level pencil, over the fraction field in u. -/
set_option autoImplicit false
noncomputable section
open Polynomial
open scoped nonZeroDivisors
namespace HarperSquare.ProveWalk

abbrev LevelCoefficientField := FractionRing (Polynomial ℂ)

def levelCoefficientMap : Polynomial ℂ →+* LevelCoefficientField := algebraMap _ _

def levelConstantMap : ℂ →+* LevelCoefficientField := levelCoefficientMap.comp C

def levelPencilBase (f : Flux) : Polynomial LevelCoefficientField :=
  (clearedTracePolynomial f).map levelCoefficientMap

def levelPencilSlope (f : Flux) : Polynomial LevelCoefficientField :=
  C (levelCoefficientMap (4*X^f.q))*X^f.q

lemma polynomial_coprime_X_of_constant {K : Type*} [Field K]
    (P : Polynomial K) (hP : P.coeff 0 ≠ 0) : IsCoprime P X := by
  refine ⟨C (P.coeff 0)⁻¹,-C (P.coeff 0)⁻¹*P.divX,?_⟩
  calc
    _ = C (P.coeff 0)⁻¹*(P-P.divX*X) := by ring
    _ = C (P.coeff 0)⁻¹*C (P.coeff 0) := by
      congr 1
      linear_combination -(Polynomial.divX_mul_X_add P)
    _ = 1 := by rw [← C_mul,inv_mul_cancel₀ hP,C_1]

lemma levelPencilBase_constant_ne_zero (f : Flux) :
    (levelPencilBase f).coeff 0 ≠ 0 := by
  rw [levelPencilBase,Polynomial.coeff_map,clearedTracePolynomial_constant]
  have hpoly : (X^2+1:Polynomial ℂ)^f.q ≠ 0 := by
    apply pow_ne_zero
    intro he
    have hh := congrArg (Polynomial.eval (0:ℂ)) he
    norm_num at hh
  intro he
  apply hpoly
  change algebraMap (Polynomial ℂ) LevelCoefficientField ((X^2+1)^f.q) = 0 at he
  exact IsFractionRing.injective (Polynomial ℂ) LevelCoefficientField
    (he.trans (map_zero _).symm)

lemma levelPencil_coprime (f : Flux) : IsCoprime (levelPencilBase f) (levelPencilSlope f) := by
  have hscalar : levelCoefficientMap (4*X^f.q) ≠ 0 := by
    have hpoly : (4*X^f.q:Polynomial ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero _ Polynomial.X_ne_zero)
    intro he
    apply hpoly
    change algebraMap (Polynomial ℂ) LevelCoefficientField (4*X^f.q) = 0 at he
    exact IsFractionRing.injective (Polynomial ℂ) LevelCoefficientField
      (he.trans (map_zero _).symm)
  have hc : IsCoprime (levelPencilBase f) (C (levelCoefficientMap (4*X^f.q))) := by
    refine ⟨0,C ((levelCoefficientMap (4*X^f.q))⁻¹),?_⟩
    rw [zero_mul,zero_add,← C_mul,inv_mul_cancel₀ hscalar,C_1]
  exact hc.mul_right ((polynomial_coprime_X_of_constant _
    (levelPencilBase_constant_ne_zero f)).pow_right)

/-- Finitely many complex levels can fail coprimality with a given
nonzero exceptional polynomial; real levels inherit this exclusion. -/
lemma actual_generic_polynomial_levels (f : Flux) (R : LevelPolynomialRing) (hR : R ≠ 0) :
    ∃ S : Finset ℂ, ∀ x ∉ S,
      IsCoprime (R.map levelCoefficientMap)
        (levelPencilBase f-C (levelConstantMap x)*levelPencilSlope f) := by
  apply polynomial_generic_levels levelConstantMap _ _ (levelPencil_coprime f)
  exact fun he => hR (Polynomial.map_injective levelCoefficientMap
    (IsFractionRing.injective (Polynomial ℂ) LevelCoefficientField) (by simpa using he))

def clearedLevelPolynomial (f : Flux) (x : ℂ) : LevelPolynomialRing :=
  clearedTracePolynomial f-C (C x)*(C (4*X^f.q)*X^f.q)

lemma clearedLevelPolynomial_eval (f : Flux) (x u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    levelPolynomialEval u z (clearedLevelPolynomial f x) =
      (u*z)^f.q*(D f u z-4*x) := by
  simp only [clearedLevelPolynomial,map_sub,map_mul,clearedTracePolynomial_eval f u z hu hz]
  simp [levelPolynomialEval]
  ring

lemma actual_generic_level_certificate (f : Flux) (R : LevelPolynomialRing) (hR : R ≠ 0) :
    ∃ S : Finset ℂ, ∀ x ∉ S, ∃ A B : LevelPolynomialRing, ∃ d : Polynomial ℂ,
      d ≠ 0 ∧ A*R+B*clearedLevelPolynomial f x = C d := by
  obtain ⟨S,hS⟩ := actual_generic_polynomial_levels f R hR
  refine ⟨S,?_⟩
  intro x hx
  apply coprime_fraction_certificate
  have hh := hS x hx
  simpa only [clearedLevelPolynomial,levelPencilBase,levelPencilSlope,
    levelConstantMap,levelCoefficientMap,RingHom.comp_apply,
    Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X] using hh

end HarperSquare.ProveWalk
