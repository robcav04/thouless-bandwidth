import HarperSquare.ProveWalk.AxialSplittingField
import HarperSquare.ProveWalk.NodePrimitiveInvariance
import HarperSquare.ProveWalk.RationalPrimitiveConstant
import HarperSquare.ProveWalk.RationalTraceExpansion

/-! Corollary B.3: the actual summed primitive descends
to rational coefficients in (u,z). Its exterior derivative is
(D^d-returnCount d)*Omega, and the two logarithmic derivatives kill
the iterated constant term. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace HarperSquare.ProveWalk

lemma rational_node_primitive (f : Flux) (d : ℕ) :
    ∃ A B : RationalLaurent,
      (fieldD f rationalUCoordinate rationalZCoordinate)^d-
        algebraMap ℂ RationalLaurent (returnCount d:ℂ) = rationalDerivativeU B-rationalDerivativeZ A := by
  classical
  letI : CharZero RationalLaurent :=
    charZero_of_injective_algebraMap (algebraMap ℂ RationalLaurent).injective
  -- B.3, second paragraph: split every intermediate node polynomial
  -- in one finite characteristic-zero field, with all multiplicities.
  let L := AxialNodeField f rationalUCoordinate rationalZCoordinate
  letI : FiniteDimensional RationalLaurent L :=
    axial_node_field_finite f rationalUCoordinate rationalZCoordinate
  letI : CharZero L := axial_node_field_charZero f rationalUCoordinate rationalZCoordinate
  letI : IsGalois RationalLaurent L :=
    axial_node_field_galois f rationalUCoordinate rationalZCoordinate
  let U : Derivation ℤ L L := extendedDerivation rationalDerivativeU
  let V : Derivation ℤ L L := extendedDerivation rationalDerivativeZ
  let u : L := algebraMap RationalLaurent L rationalUCoordinate
  let z : L := algebraMap RationalLaurent L rationalZCoordinate
  have hC (c : ℂ) : algebraMap RationalLaurent L (algebraMap ℂ RationalLaurent c) = algebraMap ℂ L c :=
    (IsScalarTower.algebraMap_apply ℂ RationalLaurent L c).symm
  have hu : u ≠ 0 := by
    intro he
    apply rationalU_nonzero
    apply (algebraMap RationalLaurent L).injective
    simpa only [map_zero] using he
  have hz : z ≠ 0 := by
    intro he
    apply rationalZ_nonzero
    apply (algebraMap RationalLaurent L).injective
    simpa only [map_zero] using he
  have hcomm (t : L) : U (V t) = V (U t) :=
    extendedDerivation_commute rationalDerivativeU rationalDerivativeZ rational_derivatives_commute t
  have hU (c : ℂ) : U (algebraMap ℂ L c) = 0 := by
    change extendedDerivation rationalDerivativeU (algebraMap ℂ L c) = 0
    rw [IsScalarTower.algebraMap_apply ℂ RationalLaurent L,
      extendedDerivation_algebraMap,rationalDerivativeU_constant,map_zero]
  have hV (c : ℂ) : V (algebraMap ℂ L c) = 0 := by
    change extendedDerivation rationalDerivativeZ (algebraMap ℂ L c) = 0
    rw [IsScalarTower.algebraMap_apply ℂ RationalLaurent L,
      extendedDerivation_algebraMap,rationalDerivativeZ_constant,map_zero]
  have hJ : algebraicLogArea U V (u*z) (z/u) = 2 := by
    have he := algebraicLogArea_extended (L := L) rationalDerivativeU rationalDerivativeZ
      (rationalUCoordinate*rationalZCoordinate) (rationalZCoordinate/rationalUCoordinate)
    have htwo : algebraMap RationalLaurent L (2:RationalLaurent) = 2 := by
      simpa using map_natCast (algebraMap RationalLaurent L) 2
    rw [rational_axial_area,htwo] at he
    simpa only [U,V,u,z,map_mul,map_div₀] using he
  have hsplit (m : ℕ) (hm : 1 ≤ m) (hmq : m ≤ f.q) :
      (fieldAxialPair (fun j => algebraMap ℂ L (omega f^j)) (u*z) (z/u) m).1.Splits ∧
      (fieldAxialPair (fun j => algebraMap ℂ L (omega f^j)) (u*z) (z/u) m).2.Splits := by
    obtain ⟨hP,hQ⟩ := axial_pairs_split_in_node_field f rationalUCoordinate rationalZCoordinate
      rationalU_nonzero rationalZ_nonzero m hm hmq
    exact mapped_axial_pairs_split f rationalUCoordinate rationalZCoordinate m hP hQ
  have hPs : ((fieldNodePolynomial f rationalUCoordinate rationalZCoordinate).map
      (algebraMap RationalLaurent L)).Splits :=
    (axial_pairs_split_in_node_field f rationalUCoordinate rationalZCoordinate
      rationalU_nonzero rationalZ_nonzero f.q f.q_pos le_rfl).1
  -- Sum the displayed primitives over displaced walks and actual nodes.
  -- The paired signs and 2*q^2 normalization are in NodePrimitiveSum.
  let A : L := nodePrimitiveComponent U f d u z
  let B : L := nodePrimitiveComponent V f d u z
  have he : algebraicCurl (extendedDerivation rationalDerivativeU) (extendedDerivation rationalDerivativeZ) A B =
      algebraMap RationalLaurent L ((fieldD f rationalUCoordinate rationalZCoordinate)^d-
        algebraMap ℂ RationalLaurent (returnCount d:ℂ)) := by
    calc
      _ = (fieldD f u z)^d-(returnCount d:L) :=
        node_primitive_curl U V hcomm f d u z hu hz hU hV hJ hsplit
      _ = _ := by
        rw [map_sub,map_pow,fieldD_map_hom (algebraMap RationalLaurent L) hC,hC,map_natCast]
  -- Symmetry in every node root, and compatibility of implicit
  -- differentiation with each permutation, descend both coefficients.
  have hA (e : L ≃ₐ[RationalLaurent] L) : e A = A :=
    node_primitive_invariant rationalDerivativeU f d rationalUCoordinate rationalZCoordinate hPs e
  have hB (e : L ≃ₐ[RationalLaurent] L) : e B = B :=
    node_primitive_invariant rationalDerivativeZ f d rationalUCoordinate rationalZCoordinate hPs e
  obtain ⟨A₀,B₀,hAB⟩ := invariant_primitive_descends rationalDerivativeU rationalDerivativeZ A B
    ((fieldD f rationalUCoordinate rationalZCoordinate)^d-algebraMap ℂ RationalLaurent (returnCount d:ℂ)) hA hB he
  exact ⟨A₀,B₀,hAB.symm⟩

lemma phase_torus_moment_proof (f : Flux) (d : ℕ) :
    CT (CT (Dsymbol f^d)) = (returnCount d:ℂ) := by
  -- B.3, last paragraph: expand the rational coefficients as iterated
  -- Laurent series. u*d/du and z*d/dz kill their own constant terms.
  obtain ⟨A,B,hAB⟩ := rational_node_primitive f d
  exact (phase_trace_constant_as_rational f d).trans
    (rational_constant_term_of_primitive _ (returnCount d:ℂ) A B hAB)

end HarperSquare.ProveWalk
