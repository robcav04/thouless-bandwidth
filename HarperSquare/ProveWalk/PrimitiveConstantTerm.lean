import HarperSquare.Core

/-! Corollary B.3, second paragraph: after a rational primitive
is expanded as iterated Laurent series, its two logarithmic derivatives
have zero iterated constant term. -/
/-! Appendix B.3 auxiliary convention: this implementation expands the
rational primitive at u=z=0 in ℂ((u))((z)). The preprint instead uses
z⁻¹ over ℂ((u⁻¹)), an expansion at infinity. This convention difference
is harmless here: D^d is a Laurent polynomial, whose constant coefficient
is unchanged by inversion, and each logarithmic derivative has zero
constant term in either convention. The formal resolvent is interpreted
coefficient by coefficient; no rational-resolvent expansion is identified
across different domains. -/
set_option autoImplicit false
noncomputable section
open scoped RatFunc LaurentSeries
namespace HarperSquare.ProveWalk

def formalLogDerivative (F : Type*) [Field F] :
    LaurentSeries F →ₗ[F] LaurentSeries F where
  toFun a := HahnSeries.ofSuppBddBelow (fun n => (n:F)*a.coeff n) (by
    refine ⟨a.order,fun n hn => ?_⟩
    contrapose! hn
    rw [Function.notMem_support,HahnSeries.coeff_eq_zero_of_lt_order hn,mul_zero])
  map_add' a b := by ext n; simp [HahnSeries.ofSuppBddBelow,mul_add]
  map_smul' r a := by ext n; simp [HahnSeries.ofSuppBddBelow,HahnSeries.coeff_smul,smul_eq_mul]; ring

lemma formalLogDerivative_constant {F : Type*} [Field F] (a : LaurentSeries F) :
    (formalLogDerivative F a).coeff 0 = 0 := by
  simp [formalLogDerivative,HahnSeries.ofSuppBddBelow]

abbrev IteratedLaurent := LaurentSeries (LaurentSeries ℂ)

def iteratedConstant (a : IteratedLaurent) : ℂ := (a.coeff 0).coeff 0

def logarithmicU (a : IteratedLaurent) : IteratedLaurent :=
  a.map (formalLogDerivative ℂ)

def logarithmicZ (a : IteratedLaurent) : IteratedLaurent :=
  formalLogDerivative (LaurentSeries ℂ) a

lemma iteratedConstant_logarithmicU (a : IteratedLaurent) :
    iteratedConstant (logarithmicU a) = 0 := by
  exact formalLogDerivative_constant (a.coeff 0)

lemma iteratedConstant_logarithmicZ (a : IteratedLaurent) :
    iteratedConstant (logarithmicZ a) = 0 := by
  unfold iteratedConstant logarithmicZ
  rw [formalLogDerivative_constant]
  rfl

/-- If P = A dlog(u) + B dlog(z), then dP/Omega has zero CT.
This lemma is the last step of B.3; constructing the summed rational
primitive A,B is a separate algebraic descent step. -/
lemma iteratedConstant_exact_form (A B : IteratedLaurent) :
    iteratedConstant (logarithmicU B-logarithmicZ A) = 0 := by
  change ((logarithmicU B-logarithmicZ A).coeff 0).coeff 0 = 0
  simp only [HahnSeries.coeff_sub]
  exact sub_eq_zero.mpr ((iteratedConstant_logarithmicU B).trans
    (iteratedConstant_logarithmicZ A).symm)

def iteratedExpansion (a : RatFunc (RatFunc ℂ)) : IteratedLaurent :=
  (a : LaurentSeries (RatFunc ℂ)).map (algebraMap (RatFunc ℂ) (LaurentSeries ℂ))

lemma iteratedExpansion_constant (a : RatFunc (RatFunc ℂ)) :
    iteratedConstant (iteratedExpansion a) = CT (CT a) := rfl

end HarperSquare.ProveWalk
