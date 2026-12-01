import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic

/-! Extension of a coordinate derivation to the field of local
meromorphic representatives, for the implicit differentiation in §6.2. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped nonZeroDivisors
namespace HarperSquare.MeanSteps
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

def derivationJet (D : Derivation ℤ R R) : R →+* TrivSqZeroExt K K where
  toFun := fun a => ⟨algebraMap R K a, algebraMap R K (D a)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by
    intro a b
    apply TrivSqZeroExt.ext
    · change algebraMap R K (a+b) = algebraMap R K a+algebraMap R K b
      exact map_add _ _ _
    · change algebraMap R K (D (a+b)) = algebraMap R K (D a)+algebraMap R K (D b)
      simp
  map_mul' := by
    intro a b
    apply TrivSqZeroExt.ext
    · change algebraMap R K (a*b) = algebraMap R K a*algebraMap R K b
      exact map_mul _ _ _
    · change algebraMap R K (D (a*b)) =
        algebraMap R K a*algebraMap R K (D b)+algebraMap R K (D a)*algebraMap R K b
      simp [Derivation.leibniz,smul_eq_mul,mul_comm]

def fractionJet (D : Derivation ℤ R R) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors R) (S := K) (g := derivationJet D)
    (fun a => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
      (isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.property)))

lemma fractionJet_map (D : Derivation ℤ R R) (a : R) :
    fractionJet D (algebraMap R K a) = derivationJet D a := IsLocalization.lift_eq _ _

lemma fractionJet_fst (D : Derivation ℤ R R) (a : K) :
    (fractionJet D a).fst = a := by
  have he : (TrivSqZeroExt.fstHom ℤ K K).toRingHom.comp (fractionJet D) = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext x
    change (fractionJet D (algebraMap R K x)).fst = algebraMap R K x
    rw [fractionJet_map]
    rfl
  exact congrArg (fun h : K →+* K => h a) he

def fractionDerivation (D : Derivation ℤ R R) : Derivation ℤ K K :=
  Derivation.mk' ((TrivSqZeroExt.sndHom K K).toAddMonoidHom.comp
    (fractionJet D).toAddMonoidHom).toIntLinearMap (by
      intro a b
      change (fractionJet D (a*b)).snd = a*(fractionJet D b).snd+b*(fractionJet D a).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, fractionJet_fst, fractionJet_fst]
      simp only [smul_eq_mul, op_smul_eq_smul]
      )

lemma fractionDerivation_map (D : Derivation ℤ R R) (a : R) :
    fractionDerivation D (algebraMap R K a) = algebraMap R K (D a) := by
  change (fractionJet D (algebraMap R K a)).snd = _
  rw [fractionJet_map]
  rfl

end HarperSquare.MeanSteps

