import HarperSquare.Core
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! §3.1: square-summable layers with the finite magnetic cell and
two internal channels. Reindexing layers gives the unitary translation;
the same finite matrix acts boundedly on every fiber. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal
namespace HarperSquare.WalkSteps

abbrev LayerCell (f : Flux) := EuclideanSpace ℂ (Bool × Fin f.q)
abbrev StackedState (f : Flux) := lp (fun _ : ℤ => LayerCell f) 2
abbrev StackedOperator (f : Flux) := StackedState f →L[ℂ] StackedState f
abbrev CellMatrix (f : Flux) := Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ

def layerIndexShift (d : ℤ) : ℤ ≃ ℤ where
  toFun n := n+d
  invFun n := n-d
  left_inv n := by simp
  right_inv n := by simp

def shiftState (f : Flux) (d : ℤ) (ψ : StackedState f) : StackedState f :=
  ⟨fun n => ψ (n+d), by
    apply memℓp_gen
    have hs := (lp.memℓp ψ).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
    exact (layerIndexShift d).summable_iff.mpr hs⟩

def layerShiftEquiv (f : Flux) (d : ℤ) : StackedState f ≃ₗᵢ[ℂ] StackedState f where
  toFun := shiftState f d
  invFun := shiftState f (-d)
  left_inv ψ := by apply lp.ext; funext n; simp [shiftState,add_assoc]
  right_inv ψ := by apply lp.ext; funext n; simp [shiftState,add_assoc]
  map_add' ψ φ := by apply lp.ext; rfl
  map_smul' c ψ := by apply lp.ext; rfl
  norm_map' ψ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ℝ≥0∞).toReal)]
    exact congrArg (fun s : ℝ => s^(1/(2:ℝ≥0∞).toReal))
      ((layerIndexShift d).tsum_eq (fun n => ‖ψ n‖^(2:ℝ≥0∞).toReal))

def layerShift (f : Flux) (d : ℤ) : StackedOperator f :=
  (layerShiftEquiv f d).toLinearIsometry.toContinuousLinearMap

lemma layerShift_apply (f : Flux) (d : ℤ) (ψ : StackedState f) (n : ℤ) :
    layerShift f d ψ n=ψ (n+d) := rfl

lemma stacked_ext {f : Flux} {ψ φ : StackedState f}
    (h : ∀ n i, ψ n i=φ n i) : ψ=φ := by
  apply lp.ext
  funext n
  apply PiLp.ext
  intro i
  exact h n i

lemma stacked_operator_ext {f : Flux} {A B : StackedOperator f}
    (h : ∀ ψ n i, A ψ n i=B ψ n i) : A=B :=
  ContinuousLinearMap.ext (fun ψ => stacked_ext (h ψ))

lemma layerShift_mul (f : Flux) (d e : ℤ) :
    layerShift f d*layerShift f e=layerShift f (d+e) := by
  apply stacked_operator_ext
  intro ψ n i
  simp only [ContinuousLinearMap.mul_apply,layerShift_apply,add_assoc]

lemma layerShift_zero (f : Flux) : layerShift f 0=1 := by
  apply stacked_operator_ext
  intro ψ n i
  simp [layerShift_apply]

lemma layerShift_adjoint (f : Flux) (d : ℤ) :
    (layerShift f d).adjoint=layerShift f (-d) := by
  change (layerShiftEquiv f d : StackedOperator f).adjoint=_
  rw [(layerShiftEquiv f d).adjoint_eq_symm]
  rfl

def fiberMatrix (f : Flux) (A : CellMatrix f) : StackedOperator f :=
  lp.mapCLM 2 (fun _ : ℤ => Matrix.toEuclideanCLM (n := Bool × Fin f.q) (𝕜 := ℂ) A)
    (norm_nonneg (Matrix.toEuclideanCLM (n := Bool × Fin f.q) (𝕜 := ℂ) A)) (fun _ => le_rfl)

lemma fiberMatrix_apply (f : Flux) (A : CellMatrix f) (ψ : StackedState f) (n : ℤ) :
    fiberMatrix f A ψ n=Matrix.toEuclideanCLM (n := Bool × Fin f.q) (𝕜 := ℂ) A (ψ n) := rfl

lemma fiberMatrix_coord (f : Flux) (A : CellMatrix f) (ψ : StackedState f)
    (n : ℤ) (i : Bool × Fin f.q) :
    fiberMatrix f A ψ n i=A.mulVec (fun j => ψ n j) i := rfl

lemma fiberMatrix_one (f : Flux) : fiberMatrix f 1=1 := by
  apply stacked_operator_ext
  intro ψ n i
  simp [fiberMatrix_coord]

lemma fiberMatrix_zero (f : Flux) : fiberMatrix f 0=0 := by
  apply stacked_operator_ext
  intro ψ n i
  simp [fiberMatrix_coord]

lemma fiberMatrix_add (f : Flux) (A B : CellMatrix f) :
    fiberMatrix f (A+B)=fiberMatrix f A+fiberMatrix f B := by
  apply stacked_operator_ext
  intro ψ n i
  simp [fiberMatrix_coord,Matrix.add_mulVec]

lemma fiberMatrix_mul (f : Flux) (A B : CellMatrix f) :
    fiberMatrix f (A*B)=fiberMatrix f A*fiberMatrix f B := by
  apply stacked_operator_ext
  intro ψ n i
  simp only [ContinuousLinearMap.mul_apply,fiberMatrix_coord,Matrix.mulVec_mulVec]

lemma fiberMatrix_adjoint (f : Flux) (A : CellMatrix f) :
    (fiberMatrix f A).adjoint=fiberMatrix f A.conjTranspose := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply ext_inner_right ℂ
  intro φ
  rw [ContinuousLinearMap.adjoint_inner_left,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [fiberMatrix_apply]
  have hstar : Matrix.toEuclideanCLM (n := Bool × Fin f.q) (𝕜 := ℂ) A.conjTranspose=(Matrix.toEuclideanCLM (n := Bool × Fin f.q) (𝕜 := ℂ) A).adjoint :=
    map_star (Matrix.toEuclideanCLM (n := Bool × Fin f.q) (𝕜 := ℂ)) A
  rw [hstar,ContinuousLinearMap.adjoint_inner_left]

lemma layerShift_fiberMatrix (f : Flux) (d : ℤ) (A : CellMatrix f) :
    layerShift f d*fiberMatrix f A=fiberMatrix f A*layerShift f d := by
  apply stacked_operator_ext
  intro ψ n i
  rfl

def unitaryStackedEquiv (f : Flux) (A : StackedOperator f)
    (hleft : A.adjoint*A=1) (hright : A*A.adjoint=1) :
    StackedState f ≃ₗᵢ[ℂ] StackedState f :=
  LinearIsometryEquiv.ofSurjective
    { A.toLinearMap with
      norm_map' := A.norm_map_iff_adjoint_comp_self.mpr hleft } (by
        intro ψ
        refine ⟨A.adjoint ψ,?_⟩
        change (A*A.adjoint) ψ=ψ
        rw [hright]
        rfl)

end HarperSquare.WalkSteps
