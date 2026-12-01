import HarperSquare.MeanSteps.AlgebraicArea
import HarperSquare.ProveWalk.PrimitiveFunctor

/-! Proposition 6.2, final paragraph of Step 3: implicit root
 derivatives, invariance under permutations with multiplicity, and descent
 of the complete area sum to the coefficient field. Taking the coefficient
 field to be C(a,b) gives the printed rational two-form. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Polynomial
namespace HarperSquare.MeanSteps
open ProveWalk
variable {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]

def phaseSplittingPolynomial (phases : ℕ → ℂ) (n : ℕ) (a b : K) : K[X] :=
  ∏ j ∈ Finset.range n,
    (fieldAxialPair (fun i => algebraMap ℂ K (phases i)) a b (j+1)).1*
    (fieldAxialPair (fun i => algebraMap ℂ K (phases i)) a b (j+1)).2

abbrev PhaseField (phases : ℕ → ℂ) (n : ℕ) (a b : K) :=
  (phaseSplittingPolynomial phases n a b).SplittingField

lemma phaseSplittingPolynomial_ne_zero (phases : ℕ → ℂ) (n : ℕ)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    phaseSplittingPolynomial phases n a b ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hd⟩ := fieldAxialPair_degree_data phases (j+1) (by omega)
    (fun k hk => hp k (by have := Finset.mem_range.mp hj; omega)) h0 a b ha hb
  apply mul_ne_zero
  · intro hz
    have hh := hd.2.2.1
    rw [hz,leadingCoeff_zero] at hh
    exact fieldConstant_ne_zero cm hcm hh.symm
  · intro hz
    have hh := hd.2.2.2.1
    rw [hz,leadingCoeff_zero] at hh
    exact fieldConstant_ne_zero cp hcp hh.symm

lemma phase_pairs_split (phases : ℕ → ℂ) (n : ℕ)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b m).1.map
      (algebraMap K (PhaseField phases n a b))).Splits ∧
    ((fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b m).2.map
      (algebraMap K (PhaseField phases n a b))).Splits := by
  classical
  let L := PhaseField phases n a b
  have hbig := Polynomial.SplittingField.splits (phaseSplittingPolynomial phases n a b)
  have hn : (phaseSplittingPolynomial phases n a b).map (algebraMap K L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr
      (phaseSplittingPolynomial_ne_zero phases n hp h0 a b ha hb)
  have hprod :
      (fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b m).1*
      (fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b m).2 ∣
      phaseSplittingPolynomial phases n a b := by
    have he := Finset.dvd_prod_of_mem
      (fun j => (fieldAxialPair (fun i => algebraMap ℂ K (phases i)) a b (j+1)).1*
        (fieldAxialPair (fun i => algebraMap ℂ K (phases i)) a b (j+1)).2)
      (Finset.mem_range.mpr (show m-1 < n by omega))
    simpa only [show m-1+1 = m by omega,phaseSplittingPolynomial] using he
  constructor
  · exact hbig.of_dvd hn (Polynomial.map_dvd (algebraMap K L) ((dvd_mul_right _ _).trans hprod))
  · exact hbig.of_dvd hn (Polynomial.map_dvd (algebraMap K L) ((dvd_mul_left _ _).trans hprod))

lemma mapped_phase_pairs {L : Type*} [Field L] [Algebra K L] [Algebra ℂ L]
    [IsScalarTower ℂ K L] (phases : ℕ → ℂ) (m : ℕ) (a b : K) :
    (fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b m).1.map (algebraMap K L) =
      (fieldAxialPair (fun j => algebraMap ℂ L (phases j))
        (algebraMap K L a) (algebraMap K L b) m).1 ∧
    (fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b m).2.map (algebraMap K L) =
      (fieldAxialPair (fun j => algebraMap ℂ L (phases j))
        (algebraMap K L a) (algebraMap K L b) m).2 := by
  have h := fieldAxialPair_map_hom (algebraMap K L)
    (fun j => algebraMap ℂ K (phases j)) m a b
  simpa only [← IsScalarTower.algebraMap_apply ℂ K L] using h

lemma root_area_descends {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (U V : Derivation ℤ K K)
    (P Q : K[X]) (b : K) (k : ℤ)
    (hsplit : (P.map (algebraMap K L)).Splits) :
    ∃ r : K, algebraMap K L r = algebraicRootSum (P.map (algebraMap K L))
      (fun η => algebraicLogArea (extendedDerivation U) (extendedDerivation V) η
        (algebraMap K L b*η^k*(Q.map (algebraMap K L)).eval η)) := by
  apply algebraicRootSum_descends P hsplit
  intro e η
  rw [algebraic_area_aut]
  congr 1
  have hQ : (Q.map (algebraMap K L)).map e.toRingHom = Q.map (algebraMap K L) := by
    rw [Polynomial.map_map]
    congr 1
    ext c
    exact e.commutes c
  have hev : e ((Q.map (algebraMap K L)).eval η) = (Q.map (algebraMap K L)).eval (e η) := by
    calc
      _ = ((Q.map (algebraMap K L)).map e.toRingHom).eval (e η) :=
        (Polynomial.eval_map_apply (p := Q.map (algebraMap K L)) e.toRingHom η).symm
      _ = _ := by rw [hQ]
  simp only [map_mul,map_zpow₀,e.commutes,hev]

/-- The descended coefficient equals n times the coordinate area as a
field identity. It therefore has the displayed rational representative
also at a collision: its value does not depend on a labeling of roots. -/
lemma phase_area_rational_identity (phases : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ j, j < n → phases j ≠ 0) (h0 : phases 0 = 1)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (U V : Derivation ℤ K K)
    (hU : ∀ c : ℂ, U (algebraMap ℂ K c) = 0)
    (hV : ∀ c : ℂ, V (algebraMap ℂ K c) = 0) :
    let L := PhaseField phases n a b
    letI : FiniteDimensional K L := inferInstance
    ∃ r : K, r = (n:K)*algebraicLogArea U V a b ∧
      algebraMap K L r = algebraicRootSum
        (fieldAxialPair (fun j => algebraMap ℂ L (phases j))
          (algebraMap K L a) (algebraMap K L b) n).1
        (fun η => algebraicLogArea (extendedDerivation U) (extendedDerivation V) η
          (restoredGain phases n (algebraMap K L a) (algebraMap K L b) η)) := by
  classical
  let L := PhaseField phases n a b
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  letI : IsGalois K L := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have hsplit := phase_pairs_split phases n hp h0 a b ha hb n hn le_rfl
  let P := (fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b n).1
  let Q := (fieldAxialPair (fun j => algebraMap ℂ K (phases j)) a b n).2
  obtain ⟨r,hr⟩ := root_area_descends (L := L) U V P Q b (-((n-1:ℕ):ℤ)) hsplit.1
  rw [(mapped_phase_pairs (L := L) phases n a b).1,
    (mapped_phase_pairs (L := L) phases n a b).2] at hr
  change algebraMap K L r = algebraicRootSum _
    (fun η => algebraicLogArea (extendedDerivation U) (extendedDerivation V) η
      (restoredGain phases n (algebraMap K L a) (algebraMap K L b) η)) at hr
  refine ⟨r,?_,hr⟩
  apply (algebraMap K L).injective
  rw [hr]
  have hconstant (D : Derivation ℤ K K) (hD : ∀ c : ℂ, D (algebraMap ℂ K c) = 0) (c : ℂ) :
      extendedDerivation (L := L) D (algebraMap ℂ L c) = 0 := by
    rw [IsScalarTower.algebraMap_apply ℂ K L,extendedDerivation_algebraMap,hD,map_zero]
  rw [field_phase_area phases n hn hp h0 _ _
    ((map_ne_zero (algebraMap K L)).mpr ha) ((map_ne_zero (algebraMap K L)).mpr hb)
    (extendedDerivation U) (extendedDerivation V) (hconstant U hU) (hconstant V hV)
    (by
      intro m hm hmn
      have hs := phase_pairs_split phases n hp h0 a b ha hb m hm hmn
      rwa [(mapped_phase_pairs (L := L) phases m a b).1,
        (mapped_phase_pairs (L := L) phases m a b).2] at hs)]
  rw [algebraicLogArea_extended,map_mul,map_natCast]

end HarperSquare.MeanSteps

