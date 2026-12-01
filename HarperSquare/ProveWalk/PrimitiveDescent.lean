import HarperSquare.ProveWalk.DisplacedMonomialPrimitive
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Derivation.Lie

/-! Corollary B.3, second paragraph: implicit differentiation
in the finite splitting field and descent of the root-permutation
invariant primitive coefficients. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

variable {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
  [FiniteDimensional K L]

def extendedDerivation (D : Derivation ℤ K K) : Derivation ℤ L L := by
  letI : Differential K := ⟨D⟩
  letI := Differential.differentialFiniteDimensional K L
  exact Differential.deriv

lemma extendedDerivation_algebraMap (D : Derivation ℤ K K) (a : K) :
    extendedDerivation (L := L) D (algebraMap K L a) = algebraMap K L (D a) := by
  letI : Differential K := ⟨D⟩
  letI := Differential.differentialFiniteDimensional K L
  letI := Differential.differentialAlgebraFiniteDimensional (F := K) (K := L)
  exact deriv_algebraMap a

lemma extendedDerivation_aut (D : Derivation ℤ K K) (e : L ≃ₐ[K] L) (a : L) :
    e (extendedDerivation (L := L) D a) = extendedDerivation D (e a) := by
  letI : Differential K := ⟨D⟩
  letI := Differential.differentialFiniteDimensional K L
  letI := Differential.differentialAlgebraFiniteDimensional (F := K) (K := L)
  exact Differential.algEquiv_deriv' e a

lemma derivation_zero_of_algebraic (D : Derivation ℤ L L)
    (hD : ∀ a : K, D (algebraMap K L a) = 0) : D = 0 := by
  letI : Differential K := ⟨0⟩
  let d : {_a : Differential L // DifferentialAlgebra K L} := by
    letI : Differential L := ⟨D⟩
    exact ⟨inferInstance,⟨fun a => by
      change D (algebraMap K L a) = algebraMap K L 0
      simpa using hD a⟩⟩
  let z : {_a : Differential L // DifferentialAlgebra K L} := by
    letI : Differential L := ⟨0⟩
    exact ⟨inferInstance,⟨fun a => by change (0:L) = algebraMap K L 0; simp⟩⟩
  letI := Differential.uniqueDifferentialAlgebraFiniteDimensional (F := K) (K := L)
  have he : d = z := Subsingleton.elim _ _
  exact congrArg (fun a => a.1.deriv) he

lemma extendedDerivation_commute (U V : Derivation ℤ K K)
    (hcomm : ∀ a, U (V a) = V (U a)) (t : L) :
    extendedDerivation (L := L) U (extendedDerivation (L := L) V t) =
      extendedDerivation (L := L) V (extendedDerivation (L := L) U t) := by
  have hz : ⁅extendedDerivation (L := L) U,extendedDerivation (L := L) V⁆ = 0 := by
    apply derivation_zero_of_algebraic (K := K)
    intro a
    simp only [Derivation.commutator_apply,extendedDerivation_algebraMap,hcomm,sub_self]
  have he := congrArg (fun D : Derivation ℤ L L => D t) hz
  exact sub_eq_zero.mp he

lemma invariant_is_rational [IsGalois K L] (A : L)
    (hA : ∀ e : L ≃ₐ[K] L, e A = A) : ∃ a : K, algebraMap K L a = A := by
  have hm : A ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
    rintro ⟨e,he⟩
    exact hA e
  have hb : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ :=
    (IsGalois.tfae.out 1 2).mp (inferInstance : IsGalois K L)
  rw [hb,IntermediateField.mem_bot] at hm
  exact hm

lemma invariant_primitive_descends [IsGalois K L] (U V : Derivation ℤ K K)
    (A B : L) (a : K)
    (hA : ∀ e : L ≃ₐ[K] L, e A = A) (hB : ∀ e : L ≃ₐ[K] L, e B = B)
    (he : algebraicCurl (extendedDerivation U) (extendedDerivation V) A B =
      algebraMap K L a) :
    ∃ A₀ B₀ : K, algebraicCurl U V A₀ B₀ = a := by
  obtain ⟨A₀,hA₀⟩ := invariant_is_rational A hA
  obtain ⟨B₀,hB₀⟩ := invariant_is_rational B hB
  refine ⟨A₀,B₀,?_⟩
  apply (algebraMap K L).injective
  unfold algebraicCurl at he ⊢
  rw [map_sub,← extendedDerivation_algebraMap,← extendedDerivation_algebraMap,hA₀,hB₀]
  exact he

end HarperSquare.ProveWalk
