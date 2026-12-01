import HarperSquare.ProveWalk.RationalLaurentField
import HarperSquare.ProveWalk.DisplacedMonomialPrimitive

/-! Corollary B.3: the coordinate area form and the
last constant-term step for an actual rational primitive. The
existence of the summed node primitive is not assumed here. -/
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
namespace HarperSquare.ProveWalk

lemma rationalU_nonzero : rationalUCoordinate ≠ 0 := by
  intro he
  exact formalU_nonzero (congrArg (fun a : RationalLaurent => (a:IteratedLaurent)) he)

lemma rationalZ_nonzero : rationalZCoordinate ≠ 0 := by
  intro he
  exact formalZ_nonzero (congrArg (fun a : RationalLaurent => (a:IteratedLaurent)) he)

lemma rationalDerivativeU_constant (c : ℂ) :
    rationalDerivativeU (algebraMap ℂ RationalLaurent c) = 0 := by
  apply Subtype.ext
  exact logarithmicU_formalConstant c

lemma rationalDerivativeZ_constant (c : ℂ) :
    rationalDerivativeZ (algebraMap ℂ RationalLaurent c) = 0 := by
  apply Subtype.ext
  exact logarithmicZ_formalConstant c

lemma rationalDerivativeU_coordinates :
    rationalDerivativeU rationalUCoordinate = rationalUCoordinate ∧
      rationalDerivativeU rationalZCoordinate = 0 := by
  constructor
  · apply Subtype.ext; exact logarithmicU_coordinates.1
  · apply Subtype.ext; exact logarithmicU_coordinates.2

lemma rationalDerivativeZ_coordinates :
    rationalDerivativeZ rationalUCoordinate = 0 ∧
      rationalDerivativeZ rationalZCoordinate = rationalZCoordinate := by
  constructor
  · apply Subtype.ext; exact logarithmicZ_coordinates.1
  · apply Subtype.ext; exact logarithmicZ_coordinates.2

lemma rational_axial_area :
    algebraicLogArea rationalDerivativeU rationalDerivativeZ
      (rationalUCoordinate*rationalZCoordinate) (rationalZCoordinate/rationalUCoordinate) = 2 := by
  unfold algebraicLogArea
  simp only [Derivation.leibniz,Derivation.leibniz_div,smul_eq_mul,
    rationalDerivativeU_coordinates.1,rationalDerivativeU_coordinates.2,
    rationalDerivativeZ_coordinates.1,rationalDerivativeZ_coordinates.2]
  field_simp [rationalU_nonzero,rationalZ_nonzero]
  <;> ring

lemma rational_constant_term_of_primitive (a : RationalLaurent) (c : ℂ)
    (A B : RationalLaurent)
    (he : a-algebraMap ℂ RationalLaurent c = rationalDerivativeU B-rationalDerivativeZ A) :
    iteratedConstant (a:IteratedLaurent) = c := by
  have hh := congrArg (fun t : RationalLaurent => (t:IteratedLaurent)) he
  change (a:IteratedLaurent)-formalConstant c = logarithmicU B-logarithmicZ A at hh
  have hc := iteratedConstant_exact_form (A:IteratedLaurent) (B:IteratedLaurent)
  rw [← hh] at hc
  unfold iteratedConstant at hc ⊢
  rw [HahnSeries.coeff_sub,HahnSeries.coeff_sub] at hc
  have hconstant : ((formalConstant c).coeff 0).coeff 0 = c := by
    simp [formalConstant,HahnSeries.C_apply]
  rw [hconstant] at hc
  exact sub_eq_zero.mp hc

end HarperSquare.ProveWalk
