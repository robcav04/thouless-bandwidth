import HarperSquare.MeanSteps.RationalContinuation
import HarperSquare.ProveWalk.RationalPrimitiveConstant

/-! The rational coefficient field specialization of Proposition 6.2.
The coefficient below is relative to d log u ∧ d log z. Thus 2q is
exactly the first displayed area identity in diagonal coordinates;
the two square-root choices multiply it by q. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace HarperSquare.MeanSteps
open ProveWalk

lemma rational_node_area (f : Flux) :
    let K := RationalLaurent
    letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
    let a := rationalUCoordinate*rationalZCoordinate
    let b := rationalZCoordinate/rationalUCoordinate
    let L := PhaseField (fun j => omega f^j) f.q a b
    letI : FiniteDimensional K L := inferInstance
    ∃ r : K, r = 2*f.q ∧ algebraMap K L r =
      algebraicRootSum
        (fieldAxialPair (fun j => algebraMap ℂ L (omega f^j))
          (algebraMap K L a) (algebraMap K L b) f.q).1
        (fun η => algebraicLogArea (extendedDerivation rationalDerivativeU)
          (extendedDerivation rationalDerivativeZ) η
          (restoredGain (fun j => omega f^j) f.q (algebraMap K L a) (algebraMap K L b) η)) := by
  letI : CharZero RationalLaurent :=
    charZero_of_injective_algebraMap (algebraMap ℂ RationalLaurent).injective
  obtain ⟨r,hr,hs⟩ := phase_area_rational_identity (fun j => omega f^j) f.q f.q_pos
    (fun j _ => pow_ne_zero _ (Complex.exp_ne_zero _)) (by simp)
    (rationalUCoordinate*rationalZCoordinate) (rationalZCoordinate/rationalUCoordinate)
    (mul_ne_zero rationalU_nonzero rationalZ_nonzero) (div_ne_zero rationalZ_nonzero rationalU_nonzero)
    rationalDerivativeU rationalDerivativeZ rationalDerivativeU_constant rationalDerivativeZ_constant
  refine ⟨r,?_,hs⟩
  rw [hr,rational_axial_area]
  ring

end HarperSquare.MeanSteps

