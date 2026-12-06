import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The actual almost Mathieu operator

The Hilbert space, bounded operator, and real spectral set used here have their
usual meanings. The measure formula is not used in any definition.
-/

noncomputable section

open scoped ENNReal NNReal ComplexConjugate
open scoped InnerProductSpace
open scoped lp
open MeasureTheory

namespace AubryAndre

abbrev State := lp (fun _ : ℤ => ℂ) 2

instance : Nontrivial State := by
  refine ⟨⟨0, lp.single 2 (0 : ℤ) (1 : ℂ), ?_⟩⟩
  intro h
  have h₀ := congrArg (fun u : State => u 0) h
  simp at h₀

private theorem state_summable_sq (u : State) : Summable (fun n => ‖u n‖ ^ 2) := by
  simpa using (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private theorem state_norm_sq (u : State) : ‖u‖ ^ 2 = ∑' n, ‖u n‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

/-- Translation with the convention `(shift k u) n = u (n + k)`. -/
def shiftLinear (k : ℤ) : State →ₗ[ℂ] State where
  toFun u := ⟨fun n => u (n + k), by
    apply memℓp_gen
    have hu : Summable (fun n : ℤ => ‖u n‖ ^ (2 : ℝ)) :=
      (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [Function.comp_def, ENNReal.toReal_ofNat] using
      hu.comp_injective (add_left_injective k)⟩
  map_add' u v := by ext n; rfl
  map_smul' c u := by ext n; rfl

@[simp] theorem shiftLinear_apply (k : ℤ) (u : State) (n : ℤ) :
    shiftLinear k u n = u (n + k) := rfl

theorem shiftLinear_norm (k : ℤ) (u : State) : ‖shiftLinear k u‖ = ‖u‖ := by
  have hsq : ‖shiftLinear k u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [state_norm_sq, state_norm_sq]
    exact (Equiv.addRight k).tsum_eq (fun n => ‖u n‖ ^ 2)
  nlinarith [norm_nonneg (shiftLinear k u), norm_nonneg u]

def shift (k : ℤ) : State →L[ℂ] State :=
  (shiftLinear k).mkContinuous 1 (by intro u; simp [shiftLinear_norm])

@[simp] theorem shift_apply (k : ℤ) (u : State) (n : ℤ) :
    shift k u n = u (n + k) := rfl

theorem shift_norm_le (k : ℤ) : ‖shift k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  simpa [shift] using (shiftLinear_norm k u).le

theorem shift_adjoint (k : ℤ) : ContinuousLinearMap.adjoint (shift k) = shift (-k) := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro u v
  simp only [lp.inner_eq_tsum, shift_apply]
  have ht := (Equiv.addRight k).tsum_eq (fun n => ⟪u (n + -k), v n⟫_ℂ)
  simpa using ht.symm

private theorem multiplier_mem (a : ℤ → ℂ) (C : ℝ) (_hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (u : State) : Memℓp (fun n => a n * u n) 2 := by
  have hm : Summable (fun n : ℤ => ‖a n * u n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n : ℤ => sq_nonneg ‖a n * u n‖)
      (fun n => ?_) ((state_summable_sq u).mul_left (C ^ 2))
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
      (sq_nonneg _)
  apply memℓp_gen
  simpa using hm

/-- Multiplication by a bounded complex sequence. -/
def multiplierLinear (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) : State →ₗ[ℂ] State where
  toFun u := ⟨fun n => a n * u n, multiplier_mem a C hC ha u⟩
  map_add' u v := by ext n; exact mul_add _ _ _
  map_smul' c u := by ext n; exact mul_left_comm _ _ _

theorem multiplierLinear_bound (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (u : State) :
    ‖multiplierLinear a C hC ha u‖ ≤ C * ‖u‖ := by
  have hsq : ‖multiplierLinear a C hC ha u‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
    rw [state_norm_sq, state_norm_sq, ← tsum_mul_left]
    apply Summable.tsum_le_tsum _ (state_summable_sq _)
      ((state_summable_sq u).mul_left (C ^ 2))
    intro n
    change ‖a n * u n‖ ^ 2 ≤ C ^ 2 * ‖u n‖ ^ 2
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
      (sq_nonneg _)
  nlinarith [norm_nonneg (multiplierLinear a C hC ha u), norm_nonneg u,
    mul_nonneg hC (norm_nonneg u)]

def multiplier (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) : State →L[ℂ] State :=
  (multiplierLinear a C hC ha).mkContinuous C (multiplierLinear_bound a C hC ha)

@[simp] theorem multiplier_apply (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (u : State) (n : ℤ) :
    multiplier a C hC ha u n = a n * u n := rfl

theorem multiplier_norm_le (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) : ‖multiplier a C hC ha‖ ≤ C := by
  exact ContinuousLinearMap.opNorm_le_bound _ hC (multiplierLinear_bound a C hC ha)

def potential (α lam θ : ℝ) (n : ℤ) : ℝ :=
  2 * lam * Real.cos (2 * Real.pi * (α * n + θ))

theorem potential_bound (α lam θ : ℝ) (n : ℤ) : |potential α lam θ n| ≤ 2 * |lam| := by
  dsimp [potential]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity : 0 ≤ 2 * |lam|)

@[simp] theorem potential_zero (α θ : ℝ) (n : ℤ) : potential α 0 θ n = 0 := by
  simp [potential]

theorem potential_translation (α lam θ : ℝ) (k n : ℤ) :
    potential α lam θ (n + k) = potential α lam (θ + α * k) n := by
  unfold potential
  push_cast
  congr 2
  ring

def potentialOperator (α lam θ : ℝ) : State →L[ℂ] State :=
  multiplier (fun n => (potential α lam θ n : ℂ)) (2 * |lam|) (by positivity)
    (by intro n; simpa using potential_bound α lam θ n)

theorem potentialOperator_selfAdjoint (α lam θ : ℝ) :
    IsSelfAdjoint (potentialOperator α lam θ) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  simp only [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  change ⟪(potential α lam θ n : ℂ) * u n, v n⟫_ℂ =
    ⟪u n, (potential α lam θ n : ℂ) * v n⟫_ℂ
  simp [RCLike.inner_apply, mul_comm, mul_left_comm, mul_assoc]

/-- The almost Mathieu operator on the complex Hilbert space ℓ²(ℤ). -/
def almostMathieu (α lam θ : ℝ) : State →L[ℂ] State :=
  shift 1 + shift (-1) + potentialOperator α lam θ

@[simp] theorem almostMathieu_apply (α lam θ : ℝ) (u : State) (n : ℤ) :
    almostMathieu α lam θ u n =
      u (n + 1) + u (n - 1) + (potential α lam θ n : ℂ) * u n := by
  rfl

@[simp] theorem almostMathieu_zero (α θ : ℝ) :
    almostMathieu α 0 θ = shift 1 + shift (-1) := by
  ext u n
  simp [almostMathieu_apply, potentialOperator, potential, sub_eq_add_neg]

theorem almostMathieu_norm_le (α lam θ : ℝ) :
    ‖almostMathieu α lam θ‖ ≤ 2 + 2 * |lam| := by
  have hv : ‖potentialOperator α lam θ‖ ≤ 2 * |lam| :=
    multiplier_norm_le _ _ _ _
  have h := (norm_add_le (shift 1 + shift (-1)) (potentialOperator α lam θ)).trans
    (add_le_add ((norm_add_le _ _).trans
      (add_le_add (shift_norm_le 1) (shift_norm_le (-1)))) hv)
  norm_num only [one_add_one_eq_two] at h
  exact h

theorem almostMathieu_selfAdjoint (α lam θ : ℝ) :
    IsSelfAdjoint (almostMathieu α lam θ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [almostMathieu, map_add, shift_adjoint, neg_neg]
  rw [IsSelfAdjoint.adjoint_eq (potentialOperator_selfAdjoint α lam θ)]
  ac_rfl

/-- Real energies belonging to the usual complex operator spectrum. -/
def realSpectrum (α lam θ : ℝ) : Set ℝ :=
  {E | (E : ℂ) ∈ spectrum ℂ (almostMathieu α lam θ)}

theorem realSpectrum_subset (α lam θ : ℝ) :
    realSpectrum α lam θ ⊆ Set.Icc (-(2 + 2 * |lam|)) (2 + 2 * |lam|) := by
  intro E hE
  have h := (spectrum.norm_le_norm_of_mem hE).trans (almostMathieu_norm_le α lam θ)
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_le, Set.mem_Icc] using h

end AubryAndre
