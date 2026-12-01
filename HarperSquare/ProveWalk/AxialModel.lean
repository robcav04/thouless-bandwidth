import HarperSquare.ProveWalk.GenericRootCharts

/-! The literal recurrence of Proposition 6.2, Step 1, over the
localized coefficient ring. The two coordinate variables are units; fixed
phases and their inverses enter through the constant coefficient map. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk

def axialModelA : AxialParametersˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S := AxialParameters) axialParameterDenom
    (show MvPolynomial.X (0 : Fin 2) ∣ axialParameterDenom from ⟨MvPolynomial.X 1,rfl⟩)).unit

def axialModelB : AxialParametersˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S := AxialParameters) axialParameterDenom
    (show MvPolynomial.X (1 : Fin 2) ∣ axialParameterDenom from
      ⟨MvPolynomial.X 0,mul_comm _ _⟩)).unit

def axialModelConstant : ℂ →+* AxialParameters :=
  (algebraMap AxialParameterRing AxialParameters).comp MvPolynomial.C

@[simp] lemma axialModelA_coe : (axialModelA : AxialParameters) =
    algebraMap AxialParameterRing AxialParameters (MvPolynomial.X 0) := IsUnit.unit_spec _

@[simp] lemma axialModelB_coe : (axialModelB : AxialParameters) =
    algebraMap AxialParameterRing AxialParameters (MvPolynomial.X 1) := IsUnit.unit_spec _

@[simp] lemma axialModelA_eval (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    axialParameterEval p hp (axialModelA : AxialParameters) = p.1 := by
  rw [axialModelA_coe,axialParameterEval_map]
  simp

@[simp] lemma axialModelB_eval (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    axialParameterEval p hp (axialModelB : AxialParameters) = p.2 := by
  rw [axialModelB_coe,axialParameterEval_map]
  simp

@[simp] lemma axialModelConstant_eval (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (c : ℂ) :
    axialParameterEval p hp (axialModelConstant c) = c := by
  simp [axialModelConstant]

@[simp] lemma axialModelA_inv_eval (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    axialParameterEval p hp (↑(axialModelA⁻¹) : AxialParameters) = (p.1)⁻¹ := by
  apply mul_left_cancel₀ hp.1
  rw [mul_inv_cancel₀ hp.1]
  calc
    _ = axialParameterEval p hp (axialModelA : AxialParameters)*
        axialParameterEval p hp (↑(axialModelA⁻¹) : AxialParameters) := by rw [axialModelA_eval]
    _ = axialParameterEval p hp ((axialModelA : AxialParameters)*(↑(axialModelA⁻¹) : AxialParameters)) :=
      (map_mul _ _ _).symm
    _ = 1 := by simp [hp.1]

@[simp] lemma axialModelB_inv_eval (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    axialParameterEval p hp (↑(axialModelB⁻¹) : AxialParameters) = (p.2)⁻¹ := by
  apply mul_left_cancel₀ hp.2
  rw [mul_inv_cancel₀ hp.2]
  calc
    _ = axialParameterEval p hp (axialModelB : AxialParameters)*
        axialParameterEval p hp (↑(axialModelB⁻¹) : AxialParameters) := by rw [axialModelB_eval]
    _ = axialParameterEval p hp ((axialModelB : AxialParameters)*(↑(axialModelB⁻¹) : AxialParameters)) :=
      (map_mul _ _ _).symm
    _ = 1 := by simp [hp.2]

def axialModelPair (phases : ℕ → ℂ) : ℕ → Polynomial AxialParameters × Polynomial AxialParameters
  | 0 => (0,1)
  | 1 => (C (axialModelA : AxialParameters)-X,1)
  | n+2 =>
    let old := axialModelPair phases (n+1)
    let plus := C (axialModelB : AxialParameters)*X*old.2+
      (X-C (axialModelConstant ((phases (n+1))⁻¹)*(↑(axialModelA⁻¹) : AxialParameters)))*old.1
    (C (↑(axialModelB⁻¹) : AxialParameters)*X*old.1+
      (C (axialModelA : AxialParameters)-C (axialModelConstant (phases (n+1)))*X)*plus,plus)

end HarperSquare.ProveWalk
