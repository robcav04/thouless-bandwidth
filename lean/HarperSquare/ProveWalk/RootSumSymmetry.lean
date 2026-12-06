import HarperSquare.ProveWalk.PrimitiveDescent
import Mathlib.Data.Multiset.Fintype
import Mathlib.Algebra.Polynomial.Splits

/-! Corollary B.3, second paragraph: the sum over all
node roots, with their original multiplicities, is invariant under
every root permutation induced by a splitting-field automorphism. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk

variable {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
  [FiniteDimensional K L]

def algebraicRootSum (P : L[X]) (F : L → L) : L := (P.roots.map F).sum

lemma algebraicRootSum_eq_fintype [DecidableEq L] (P : L[X]) (F : L → L) :
    algebraicRootSum P F = ∑ t : P.roots.ToType, F (t:L) := by
  classical
  unfold algebraicRootSum
  change (P.roots.map F).sum =
    ((Finset.univ : Finset P.roots.ToType).val.map (fun t : P.roots.ToType => F (t:L))).sum
  rw [Multiset.map_univ]

lemma algebraicRootSum_aut (P : K[X]) (hP : (P.map (algebraMap K L)).Splits)
    (F : L → L) (e : L ≃ₐ[K] L) (hF : ∀ t, e (F t) = F (e t)) :
    e (algebraicRootSum (P.map (algebraMap K L)) F) =
      algebraicRootSum (P.map (algebraMap K L)) F := by
  have hmap : (P.map (algebraMap K L)).map e.toRingHom = P.map (algebraMap K L) := by
    rw [Polynomial.map_map]
    congr 1
    ext c
    exact e.commutes c
  have hroots : (P.map (algebraMap K L)).roots.map e = (P.map (algebraMap K L)).roots := by
    have he := hP.roots_map_of_injective (i := e.toRingHom) e.injective
    rw [hmap] at he
    exact he.symm
  unfold algebraicRootSum
  rw [map_multiset_sum]
  have he : ((P.map (algebraMap K L)).roots.map F).map e =
      ((P.map (algebraMap K L)).roots.map e).map F := by
    simp only [Multiset.map_map]
    apply congrArg (fun g => (P.map (algebraMap K L)).roots.map g)
    funext t
    exact hF t
  rw [he,hroots]

lemma algebraicRootSum_descends [IsGalois K L] (P : K[X])
    (hP : (P.map (algebraMap K L)).Splits) (F : L → L)
    (hF : ∀ (e : L ≃ₐ[K] L) t, e (F t) = F (e t)) :
    ∃ a : K, algebraMap K L a = algebraicRootSum (P.map (algebraMap K L)) F := by
  apply invariant_is_rational
  intro e
  exact algebraicRootSum_aut P hP F e (hF e)

end HarperSquare.ProveWalk
