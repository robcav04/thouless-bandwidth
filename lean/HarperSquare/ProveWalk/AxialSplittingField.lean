import HarperSquare.ProveWalk.FieldAxialArea
import Mathlib.FieldTheory.Galois.Basic

/-! Corollary B.3, second paragraph: use one finite
splitting field for all cleared pairs in the axial induction.
Repeated polynomial factors are retained; characteristic zero makes
the field extension separable without discarding node multiplicities. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk
variable {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]

def axialSplittingPolynomial (f : Flux) (u z : K) : K[X] :=
  ∏ j ∈ Finset.range f.q,
    (fieldAxialPair (fun i => algebraMap ℂ K (omega f^i)) (u*z) (z/u) (j+1)).1*
    (fieldAxialPair (fun i => algebraMap ℂ K (omega f^i)) (u*z) (z/u) (j+1)).2

abbrev AxialNodeField (f : Flux) (u z : K) := (axialSplittingPolynomial f u z).SplittingField

lemma axialSplittingPolynomial_ne_zero (f : Flux) (u z : K) (hu : u ≠ 0) (hz : z ≠ 0) :
    axialSplittingPolynomial f u z ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hd := field_pair_normalization (fun i => omega f^i) (j+1) (by omega)
    (fun i hi => pow_ne_zero _ (Complex.exp_ne_zero _)) (by simp)
    (u*z) (z/u) (mul_ne_zero hu hz) (div_ne_zero hz hu) (0:Derivation ℤ K K) 0
    (by intro c; simp) (by intro c; simp)
  apply mul_ne_zero
  · intro he
    exact hd.p_zero_ne (mul_ne_zero hu hz) (by rw [he,eval_zero])
  · intro he
    exact hd.q_zero_ne (by rw [he,eval_zero])

lemma axial_pair_dvd_splitting_polynomial (f : Flux) (u z : K) (m : ℕ)
    (hm : 1 ≤ m) (hmq : m ≤ f.q) :
    (fieldAxialPair (fun i => algebraMap ℂ K (omega f^i)) (u*z) (z/u) m).1 ∣
      axialSplittingPolynomial f u z ∧
    (fieldAxialPair (fun i => algebraMap ℂ K (omega f^i)) (u*z) (z/u) m).2 ∣
      axialSplittingPolynomial f u z := by
  have hprod :
      (fieldAxialPair (fun i => algebraMap ℂ K (omega f^i)) (u*z) (z/u) m).1*
      (fieldAxialPair (fun i => algebraMap ℂ K (omega f^i)) (u*z) (z/u) m).2 ∣
      axialSplittingPolynomial f u z := by
    have he := Finset.dvd_prod_of_mem
      (fun j => (fieldAxialPair (fun i => algebraMap ℂ K (omega f^i)) (u*z) (z/u) (j+1)).1*
        (fieldAxialPair (fun i => algebraMap ℂ K (omega f^i)) (u*z) (z/u) (j+1)).2)
      (Finset.mem_range.mpr (show m-1 < f.q by omega))
    simpa only [show m-1+1 = m by omega,axialSplittingPolynomial] using he
  exact ⟨(dvd_mul_right _ _).trans hprod,(dvd_mul_left _ _).trans hprod⟩

lemma axial_node_field_finite (f : Flux) (u z : K) : FiniteDimensional K (AxialNodeField f u z) :=
  inferInstance

lemma axial_node_field_charZero (f : Flux) (u z : K) : CharZero (AxialNodeField f u z) :=
  charZero_of_injective_algebraMap (algebraMap K (AxialNodeField f u z)).injective

lemma axial_node_field_galois (f : Flux) (u z : K) : IsGalois K (AxialNodeField f u z) :=
  isGalois_iff.mpr ⟨inferInstance,inferInstance⟩

lemma axial_pairs_split_in_node_field (f : Flux) (u z : K) (hu : u ≠ 0) (hz : z ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) (hmq : m ≤ f.q) :
    ((fieldAxialPair (fun i => algebraMap ℂ K (omega f^i)) (u*z) (z/u) m).1.map
      (algebraMap K (AxialNodeField f u z))).Splits ∧
    ((fieldAxialPair (fun i => algebraMap ℂ K (omega f^i)) (u*z) (z/u) m).2.map
      (algebraMap K (AxialNodeField f u z))).Splits := by
  have hbig := Polynomial.SplittingField.splits (axialSplittingPolynomial f u z)
  have hn : (axialSplittingPolynomial f u z).map (algebraMap K (AxialNodeField f u z)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K (AxialNodeField f u z)).injective).mpr
      (axialSplittingPolynomial_ne_zero f u z hu hz)
  obtain ⟨hP,hQ⟩ := axial_pair_dvd_splitting_polynomial f u z m hm hmq
  constructor
  · apply hbig.of_dvd hn
    obtain ⟨Q,hQ⟩ := hP
    refine ⟨Q.map (algebraMap K (AxialNodeField f u z)),?_⟩
    have he := congrArg (Polynomial.map (algebraMap K (AxialNodeField f u z))) hQ
    simpa only [Polynomial.map_mul] using he
  · apply hbig.of_dvd hn
    obtain ⟨Q,hQ⟩ := hQ
    refine ⟨Q.map (algebraMap K (AxialNodeField f u z)),?_⟩
    have he := congrArg (Polynomial.map (algebraMap K (AxialNodeField f u z))) hQ
    simpa only [Polynomial.map_mul] using he

lemma mapped_axial_pairs_split {L : Type*} [Field L] [Algebra K L] [Algebra ℂ L]
    [IsScalarTower ℂ K L] (f : Flux) (u z : K) (m : ℕ)
    (hP : ((fieldAxialPair (fun i => algebraMap ℂ K (omega f^i)) (u*z) (z/u) m).1.map
      (algebraMap K L)).Splits)
    (hQ : ((fieldAxialPair (fun i => algebraMap ℂ K (omega f^i)) (u*z) (z/u) m).2.map
      (algebraMap K L)).Splits) :
    (fieldAxialPair (fun i => algebraMap ℂ L (omega f^i))
      (algebraMap K L u*algebraMap K L z) (algebraMap K L z/algebraMap K L u) m).1.Splits ∧
    (fieldAxialPair (fun i => algebraMap ℂ L (omega f^i))
      (algebraMap K L u*algebraMap K L z) (algebraMap K L z/algebraMap K L u) m).2.Splits := by
  have he := fieldAxialPair_map_hom (algebraMap K L) (fun i => algebraMap ℂ K (omega f^i)) m (u*z) (z/u)
  rw [he.1] at hP
  rw [he.2] at hQ
  constructor
  · simpa only [map_mul,map_div₀,← IsScalarTower.algebraMap_apply ℂ K L] using hP
  · simpa only [map_mul,map_div₀,← IsScalarTower.algebraMap_apply ℂ K L] using hQ

end HarperSquare.ProveWalk
