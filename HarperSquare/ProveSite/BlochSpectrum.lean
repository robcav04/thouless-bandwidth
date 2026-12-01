import HarperSquare.ProveSite.L2Multiplication
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! Proposition 2.1: the spectrum of a continuous self-adjoint Bloch family
is the union of its finite-dimensional fibre spectra. Compactness makes
pointwise inversion continuous; full support of Haar measure makes the
L² multiplication representation faithful. -/
noncomputable section
open scoped InnerProductSpace
open MeasureTheory
namespace HarperSquare.ProveSite

theorem real_complex_spectrum {A : Type*} [Ring A] [Algebra ℂ A] [Algebra ℝ A]
    [IsScalarTower ℝ ℂ A] (a : A) (E : ℝ) :
    (E : ℂ) ∈ spectrum ℂ a ↔ E ∈ spectrum ℝ a := by
  simp only [spectrum.mem_iff]
  change (¬ IsUnit (algebraMap ℂ A (algebraMap ℝ ℂ E)-a)) ↔
    (¬ IsUnit (algebraMap ℝ A E-a))
  rw [← IsScalarTower.algebraMap_apply ℝ ℂ A]

theorem continuous_family_spectrum {X H : Type*}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (a : C(X,H →L[ℂ] H)) (ha : IsSelfAdjoint a) (E : ℝ) :
    (E : ℂ) ∈ spectrum ℂ (multiplicationRep μ a) ↔
      ∃ x, (E : ℂ) ∈ spectrum ℂ (a x) := by
  letI : CStarAlgebra C(X,H →L[ℂ] H) := inferInstance
  letI : IsometricContinuousFunctionalCalculus ℝ C(X,H →L[ℂ] H) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
  letI : IsometricContinuousFunctionalCalculus ℝ (Lp H 2 μ →L[ℂ] Lp H 2 μ) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
  rw [real_complex_spectrum,ha.map_spectrum_real (𝕜 := ℂ) (multiplicationRep (H := H) μ)
    (multiplicationRep_injective (H := H) μ) (multiplicationL2 (H := H) μ).continuous]
  simp_rw [real_complex_spectrum]
  simp only [spectrum.mem_iff,ContinuousMap.isUnit_iff_forall_isUnit,not_forall]
  rfl

theorem matrix_operator_spectrum {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) (z : ℂ) :
    z ∈ spectrum ℂ (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ) A) ↔ A.charpoly.eval z=0 := by
  rw [AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ))]
  exact Matrix.mem_spectrum_iff_isRoot_charpoly

end HarperSquare.ProveSite
