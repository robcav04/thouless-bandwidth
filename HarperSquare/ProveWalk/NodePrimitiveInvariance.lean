import HarperSquare.ProveWalk.NodePrimitiveSum
import HarperSquare.ProveWalk.PrimitiveFunctor
import HarperSquare.ProveWalk.AxialFunctor

/-! Corollary B.3, second paragraph: the actual summed
primitive coefficients are symmetric in all node roots. Uniqueness
of implicit differentiation makes every root-field automorphism
commute with their derivative factors. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  [Algebra ℂ K] [Algebra K L] [Algebra ℂ L] [IsScalarTower ℂ K L] [FiniteDimensional K L]

lemma node_aut_complex_fixed (e : L ≃ₐ[K] L) (c : ℂ) :
    e (algebraMap ℂ L c) = algebraMap ℂ L c := by
  rw [IsScalarTower.algebraMap_apply ℂ K L,e.commutes]

lemma fieldNodeGain_aut (e : L ≃ₐ[K] L) (f : Flux) (u z : K) (η : L) :
    e (fieldNodeGain f (algebraMap K L u) (algebraMap K L z) η) =
      fieldNodeGain f (algebraMap K L u) (algebraMap K L z) (e η) := by
  have he := fieldNodeGain_map_hom e.toRingHom (node_aut_complex_fixed e) f
    (algebraMap K L u) (algebraMap K L z) η
  change e (fieldNodeGain f (algebraMap K L u) (algebraMap K L z) η) =
    fieldNodeGain f (e (algebraMap K L u)) (e (algebraMap K L z)) (e η) at he
  simpa only [e.commutes] using he

lemma node_primitive_invariant [DecidableEq L] (D : Derivation ℤ K K) (f : Flux) (d : ℕ) (u z : K)
    (hsplit : ((fieldNodePolynomial f u z).map (algebraMap K L)).Splits) (e : L ≃ₐ[K] L) :
    e (nodePrimitiveComponent (extendedDerivation D) f d (algebraMap K L u) (algebraMap K L z)) =
      nodePrimitiveComponent (extendedDerivation D) f d (algebraMap K L u) (algebraMap K L z) := by
  have hP := fieldNodePolynomial_map_hom (algebraMap K L)
    (fun c => (IsScalarTower.algebraMap_apply ℂ K L c).symm) f u z
  unfold nodePrimitiveComponent
  simp only [map_mul,map_inv₀,map_pow,map_natCast]
  apply congrArg (fun t : L => ((f.q:L)^2)⁻¹*t)
  rw [← hP]
  apply algebraicRootSum_aut (fieldNodePolynomial f u z) hsplit _ e
  intro η
  have he := freeWalkPrimitiveComponent_map e.toRingHom (extendedDerivation D)
    (fun a => extendedDerivation_aut D e a) d (η^f.q)
      (fieldNodeGain f (algebraMap K L u) (algebraMap K L z) η)
  change e (freeWalkPrimitiveComponent (extendedDerivation D) d (η^f.q)
      (fieldNodeGain f (algebraMap K L u) (algebraMap K L z) η)) =
    freeWalkPrimitiveComponent (extendedDerivation D) d (e (η^f.q))
      (e (fieldNodeGain f (algebraMap K L u) (algebraMap K L z) η)) at he
  simpa only [map_pow,fieldNodeGain_aut e f u z η] using he

end HarperSquare.ProveWalk
