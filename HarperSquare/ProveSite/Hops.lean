import HarperSquare.Core

/-! Sections 1–2: magnetic translations are permutations of the square
lattice multiplied by phases of modulus one. The following construction
implements those coordinate formulas on the actual square-summable space. -/
noncomputable section
open scoped Topology ENNReal
namespace HarperSquare.ProveSite

abbrev Lattice := ℤ × ℤ
abbrev LatticeState := lp (fun _ : Lattice => ℂ) 2

def weightedPermutation (e : Lattice ≃ Lattice) (w : Lattice → ℂ)
    (hw : ∀ i, ‖w i‖ = 1) (ψ : LatticeState) : LatticeState :=
  ⟨fun i => w i * ψ (e i), by
    apply memℓp_gen
    have hs := (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have ht := e.summable_iff.mpr hs
    simpa only [Function.comp_def, norm_mul, hw, one_mul] using ht⟩

def weightedPermutationIsometry (e : Lattice ≃ Lattice) (w : Lattice → ℂ)
    (hw : ∀ i, ‖w i‖ = 1) : LatticeState →ₗᵢ[ℂ] LatticeState where
  toFun := weightedPermutation e w hw
  map_add' ψ φ := by ext i; exact mul_add _ _ _
  map_smul' c ψ := by ext i; exact mul_left_comm _ _ _
  norm_map' ψ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    change (∑' i : Lattice, ‖w i * ψ (e i)‖ ^ (2 : ℝ≥0∞).toReal) ^
      (1 / (2 : ℝ≥0∞).toReal) =
      (∑' i : Lattice, ‖ψ i‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)
    simp only [norm_mul, hw, one_mul]
    exact congrArg (fun s : ℝ => s ^ (1 / (2 : ℝ≥0∞).toReal))
      (e.tsum_eq (fun i : Lattice => ‖ψ i‖ ^ (2 : ℝ≥0∞).toReal))

def weightedPermutationEquiv (e : Lattice ≃ Lattice) (w : Lattice → ℂ)
    (hw : ∀ i, ‖w i‖ = 1) : LatticeState ≃ₗᵢ[ℂ] LatticeState :=
  LinearIsometryEquiv.ofSurjective (weightedPermutationIsometry e w hw) (by
    intro ψ
    let v : Lattice → ℂ := fun i => (w (e.symm i))⁻¹
    have hv : ∀ i, ‖v i‖ = 1 := by intro i; simp [v, norm_inv, hw]
    refine ⟨weightedPermutation e.symm v hv ψ, ?_⟩
    ext i
    have hi : w i ≠ 0 := by intro h; simpa [h] using hw i
    simp [weightedPermutationIsometry, weightedPermutation, v, hi])

theorem weightedPermutationEquiv_apply (e : Lattice ≃ Lattice) (w : Lattice → ℂ)
    (hw : ∀ i, ‖w i‖ = 1) (ψ : LatticeState) (i : Lattice) :
    weightedPermutationEquiv e w hw ψ i = w i * ψ (e i) := rfl

def latticeShift (a b : ℤ) : Lattice ≃ Lattice where
  toFun i := (i.1+a, i.2+b)
  invFun i := (i.1-a, i.2-b)
  left_inv i := by ext <;> simp
  right_inv i := by ext <;> simp

theorem omega_norm_one (f : Flux) : ‖omega f‖ = 1 := by
  simp [omega, phase, Complex.norm_exp]

def eastIsometry : LatticeState ≃ₗᵢ[ℂ] LatticeState :=
  weightedPermutationEquiv (latticeShift 1 0) (fun _ => 1) (by simp)

def northIsometry (f : Flux) : LatticeState ≃ₗᵢ[ℂ] LatticeState :=
  weightedPermutationEquiv (latticeShift 0 1) (fun i => omega f ^ i.1)
    (by intro i; simp [norm_zpow, omega_norm_one])

theorem eastIsometry_apply (ψ : LatticeState) (n m : ℤ) :
    eastIsometry ψ (n,m) = ψ (n+1,m) := by
  simp [eastIsometry, weightedPermutationEquiv_apply, latticeShift]

theorem northIsometry_apply (f : Flux) (ψ : LatticeState) (n m : ℤ) :
    northIsometry f ψ (n,m) = omega f^n*ψ (n,m+1) := by
  simp [northIsometry, weightedPermutationEquiv_apply, latticeShift]

theorem isometry_unitary (e : LatticeState ≃ₗᵢ[ℂ] LatticeState) :
    (e : LatticeState →L[ℂ] LatticeState).adjoint * e = 1 ∧
      (e : LatticeState →L[ℂ] LatticeState) *
        (e : LatticeState →L[ℂ] LatticeState).adjoint = 1 := by
  rw [e.adjoint_eq_symm]
  constructor <;> ext ψ <;> simp

end HarperSquare.ProveSite
