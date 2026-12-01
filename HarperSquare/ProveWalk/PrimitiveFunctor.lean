import HarperSquare.ProveWalk.FreeWalkPrimitiveSum
import HarperSquare.ProveWalk.PrimitiveDescent

/-! Corollary B.3, rational descent: the displayed
primitive formulas commute with every root-field automorphism and
with the uniquely extended logarithmic derivatives. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk
variable {F : Type*} [Field F] [CharZero F]

lemma diagonalPrimitiveComponent_map (φ : F →+* F) (D : Derivation ℤ F F)
    (hD : ∀ a, φ (D a) = D (φ a)) (S G : F) (r s : ℤ) :
    φ (diagonalPrimitiveComponent D S G r s) = diagonalPrimitiveComponent D (φ S) (φ G) r s := by
  have htwo : φ (2:F) = 2 := by simpa using map_natCast φ 2
  unfold diagonalPrimitiveComponent
  split_ifs <;> simp [map_zpow₀,hD,htwo]

lemma freeWalkPrimitiveComponent_map (φ : F →+* F) (D : Derivation ℤ F F)
    (hD : ∀ a, φ (D a) = D (φ a)) (d : ℕ) (S G : F) :
    φ (freeWalkPrimitiveComponent D d S G) = freeWalkPrimitiveComponent D d (φ S) (φ G) := by
  classical
  unfold freeWalkPrimitiveComponent
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hw : φ (freeWalkWeight F d i j) = freeWalkWeight F d i j := by simp [freeWalkWeight]
  rw [map_mul,hw,diagonalPrimitiveComponent_map φ D hD]

lemma algebraicLogArea_extended {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (U V : Derivation ℤ K K) (a b : K) :
    algebraicLogArea (extendedDerivation U) (extendedDerivation V)
      (algebraMap K L a) (algebraMap K L b) = algebraMap K L (algebraicLogArea U V a b) := by
  simp only [algebraicLogArea,extendedDerivation_algebraMap,map_sub,map_mul,map_div₀]

end HarperSquare.ProveWalk
