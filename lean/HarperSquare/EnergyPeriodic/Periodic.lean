import HarperSquare.EnergyPeriodic.Transfer
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Int.GCD

set_option autoImplicit false

/-!
# Periodic transfer matrices and Bloch solutions

This file proves the algebraic Bloch–transfer correspondence for the actual
second-order recurrence, and specializes periodicity to the rational-frequency
almost Mathieu potential. The determinant and discriminant identities concern
the finite products defined in `Transfer.lean`.
-/

noncomputable section

namespace AubryAndre.Periodic

open Matrix Transfer

/-- At frequency `p / q`, translation through `q` sites leaves the potential fixed. -/
theorem potential_rational_periodic (lam θ : ℝ) (p : ℤ) (q : ℕ) (hq : q ≠ 0)
    (n : ℤ) :
    potential lam ((p : ℝ) / q) θ (n + q) = potential lam ((p : ℝ) / q) θ n := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  unfold potential
  congr 1
  have hi : 2 * Real.pi * ((p : ℝ) / q * ((n + q : ℤ) : ℝ) + θ) =
      2 * Real.pi * ((p : ℝ) / q * n + θ) + p * (2 * Real.pi) := by
    push_cast
    field_simp
    ring
  rw [hi, Real.cos_add_int_mul_two_pi]

/-- The transfer product over one period, beginning at site zero. -/
def monodromy (E : ℂ) (w : ℤ → ℂ) (q : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  blockProduct E w 0 q

/-- The trace discriminant of the actual transfer product. -/
def discriminant (E : ℂ) (w : ℤ → ℂ) (q : ℕ) : ℂ :=
  (monodromy E w q).trace

/-- The one-period transfer product has determinant `1`. -/
@[simp] theorem monodromy_det (E : ℂ) (w : ℤ → ℂ) (q : ℕ) :
    (monodromy E w q).det = 1 := blockProduct_det E w 0 q

/-- A nonzero formal recurrence solution that acquires the multiplier `z` each period. -/
def IsBlochSolution (E : ℂ) (w : ℤ → ℂ) (q : ℕ) (z : ℂ) (u : ℤ → ℂ) : Prop :=
  IsSolution E w u ∧ u ≠ 0 ∧ ∀ n : ℤ, u (n + q) = z * u n

/-- An eigenvalue of the period transfer matrix, expressed by its nonzero state. -/
def IsMultiplier (E : ℂ) (w : ℤ → ℂ) (q : ℕ) (z : ℂ) : Prop :=
  ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ monodromy E w q *ᵥ v = z • v

/-- A scalar multiple of a formal solution is again a formal solution. -/
theorem solution_smul {E : ℂ} {w u : ℤ → ℂ} (hu : IsSolution E w u) (z : ℂ) :
    IsSolution E w (fun n => z * u n) := by
  intro n
  dsimp
  rw [hu n]
  ring

/-- Shifting a formal solution by a period of the potential gives another formal solution. -/
theorem solution_period_shift {E : ℂ} {w u : ℤ → ℂ} (hu : IsSolution E w u)
    (q : ℕ) (hw : ∀ n : ℤ, w (n + q) = w n) :
    IsSolution E w (fun n => u (n + q)) := by
  intro n
  have h := hu (n + q)
  rw [hw n] at h
  simpa only [add_right_comm n 1 (q : ℤ), sub_add_eq_add_sub] using h

/-- A nonzero formal solution has a nonzero consecutive-value state at every site. -/
theorem state_ne_zero {E : ℂ} {w u : ℤ → ℂ} (hu : IsSolution E w u)
    (hne : u ≠ 0) (n : ℤ) : state u n ≠ 0 := by
  intro h
  have h₀ : u n = 0 := by simpa [state] using congrFun h 0
  have h₁ : u (n - 1) = 0 := by simpa [state] using congrFun h 1
  exact hne (two_zeros hu n h₀ h₁)

/-- The initial consecutive-value state of a Bloch solution is a transfer eigenvector. -/
theorem IsBlochSolution.isMultiplier {E : ℂ} {w : ℤ → ℂ} {q : ℕ} {z : ℂ}
    {u : ℤ → ℂ} (hu : IsBlochSolution E w q z u) : IsMultiplier E w q z := by
  refine ⟨state u 0, state_ne_zero hu.1 hu.2.1 0, ?_⟩
  have hp := state_propagation hu.1 0 q
  simp only [zero_add] at hp
  unfold monodromy
  rw [← hp]
  ext i
  fin_cases i
  · simpa [state] using hu.2.2 0
  · simpa [state, add_comm, sub_eq_add_neg] using hu.2.2 (-1)

/-- Every nonzero transfer eigenvector extends uniquely to a Bloch recurrence solution. -/
theorem isMultiplier_iff_exists_bloch (E : ℂ) (w : ℤ → ℂ) (q : ℕ) (z : ℂ)
    (hw : ∀ n : ℤ, w (n + q) = w n) :
    IsMultiplier E w q z ↔ ∃ u : ℤ → ℂ, IsBlochSolution E w q z u := by
  constructor
  · rintro ⟨v, hv, heig⟩
    obtain ⟨u, hu, h₀, h₁⟩ := solution_exists E w 0 (v 0) (v 1)
    have hstate : state u 0 = v := by
      ext i
      fin_cases i
      · simpa [state] using h₀
      · simpa [state] using h₁
    have hperiod : state u q = z • state u 0 := by
      have hp := state_propagation hu 0 q
      simp only [zero_add] at hp
      rw [hp, hstate]
      exact heig
    have hbase₀ : u (0 + q) = z * u 0 := by
      simpa [state] using congrFun hperiod 0
    have hbase₁ : u ((0 - 1) + q) = z * u (0 - 1) := by
      simpa [state, add_comm, sub_eq_add_neg] using congrFun hperiod 1
    have heq : (fun n : ℤ => u (n + q)) = fun n : ℤ => z * u n :=
      solution_ext (solution_period_shift hu q hw) (solution_smul hu z) 0 hbase₀ hbase₁
    refine ⟨u, hu, ?_, fun n => congrFun heq n⟩
    intro hz
    apply hv
    rw [← hstate, hz]
    ext i
    fin_cases i <;> simp [state]
  · rintro ⟨u, hu⟩
    exact hu.isMultiplier

/-- Characteristic determinant of any determinant-one two-by-two matrix. -/
theorem det_sub_scalar (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (hM : M.det = 1) :
    (M - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = z ^ 2 - M.trace * z + 1 := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two] at *
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply,
    smul_eq_mul, Fin.reduceEq, if_true, if_false, mul_one, mul_zero, sub_zero]
  linear_combination hM

/-- The transfer characteristic polynomial has determinant-one constant term. -/
theorem monodromy_characteristic_determinant (E : ℂ) (w : ℤ → ℂ) (q : ℕ) (z : ℂ) :
    (monodromy E w q - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      z ^ 2 - discriminant E w q * z + 1 :=
  det_sub_scalar (monodromy E w q) z (monodromy_det E w q)

/-- A multiplier is exactly a root of the explicit trace quadratic. -/
theorem isMultiplier_iff_quadratic (E : ℂ) (w : ℤ → ℂ) (q : ℕ) (z : ℂ) :
    IsMultiplier E w q z ↔ z ^ 2 - discriminant E w q * z + 1 = 0 := by
  rw [← monodromy_characteristic_determinant,
    ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [IsMultiplier, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero]

/-- A transfer multiplier is always nonzero. -/
theorem IsMultiplier.ne_zero {E : ℂ} {w : ℤ → ℂ} {q : ℕ} {z : ℂ}
    (hz : IsMultiplier E w q z) : z ≠ 0 := by
  intro hzero
  have h := (isMultiplier_iff_quadratic E w q z).mp hz
  simp [hzero] at h

/-- The two transfer multipliers have the reciprocal trace relation. -/
theorem isMultiplier_iff_trace (E : ℂ) (w : ℤ → ℂ) (q : ℕ) (z : ℂ) (hz : z ≠ 0) :
    IsMultiplier E w q z ↔ discriminant E w q = z + z⁻¹ := by
  rw [isMultiplier_iff_quadratic]
  constructor
  · intro h
    field_simp
    linear_combination -h
  · intro h
    rw [h]
    field_simp
    ring

/-- Reciprocal unit complex phases sum to the real cosine. -/
theorem exp_add_inv_eq_cos (φ : ℝ) :
    Complex.exp ((φ : ℂ) * Complex.I) + (Complex.exp ((φ : ℂ) * Complex.I))⁻¹ =
      (2 * Real.cos φ : ℝ) := by
  rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

/-- A prescribed Bloch phase is a multiplier exactly at the matching trace level. -/
theorem isMultiplier_exp_iff (E : ℂ) (w : ℤ → ℂ) (q : ℕ) (φ : ℝ) :
    IsMultiplier E w q (Complex.exp ((φ : ℂ) * Complex.I)) ↔
      discriminant E w q = (2 * Real.cos φ : ℝ) := by
  rw [isMultiplier_iff_trace E w q _ (Complex.exp_ne_zero _), exp_add_inv_eq_cos]

/-- The complete Bloch–discriminant correspondence at every real Bloch phase. -/
theorem exists_bloch_exp_iff (E : ℂ) (w : ℤ → ℂ) (q : ℕ) (φ : ℝ)
    (hw : ∀ n : ℤ, w (n + q) = w n) :
    (∃ u : ℤ → ℂ, IsBlochSolution E w q (Complex.exp ((φ : ℂ) * Complex.I)) u) ↔
      discriminant E w q = (2 * Real.cos φ : ℝ) :=
  (isMultiplier_iff_exists_bloch E w q _ hw).symm.trans
    (isMultiplier_exp_iff E w q φ)

/-- Moving the initial point one site conjugates the period matrix by one transfer step. -/
theorem blockProduct_period_conjugate (E : ℂ) (w : ℤ → ℂ) (m : ℤ) (q : ℕ)
    (hw : w (m + q) = w m) :
    blockProduct E w (m + 1) q =
      oneStep E (w m) * blockProduct E w m q * inverseStep E (w m) := by
  have h : oneStep E (w m) * blockProduct E w m q =
      blockProduct E w (m + 1) q * oneStep E (w m) := by
    calc
      _ = blockProduct E w m (q + 1) := by rw [blockProduct, hw]
      _ = blockProduct E w (m + 1) q * oneStep E (w m) := by
        rw [blockProduct_add]
        simp [blockProduct]
  rw [h, Matrix.mul_assoc, oneStep_mul_inverseStep, Matrix.mul_one]

/-- The trace of a period transfer product is independent of a one-site starting shift. -/
theorem blockProduct_period_trace_shift (E : ℂ) (w : ℤ → ℂ) (m : ℤ) (q : ℕ)
    (hw : w (m + q) = w m) :
    (blockProduct E w (m + 1) q).trace = (blockProduct E w m q).trace := by
  rw [blockProduct_period_conjugate E w m q hw, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, inverseStep_mul_oneStep, Matrix.one_mul]

/-- Every starting site gives the same trace for a product over a potential period. -/
theorem blockProduct_period_trace (E : ℂ) (w : ℤ → ℂ) (m : ℤ) (q : ℕ)
    (hw : ∀ n : ℤ, w (n + q) = w n) :
    (blockProduct E w m q).trace = discriminant E w q := by
  refine Int.inductionOn' m 0 rfl ?_ ?_
  · intro n _ hn
    rw [blockProduct_period_trace_shift E w n q (hw n), hn]
  · intro n _ hn
    have h := blockProduct_period_trace_shift E w (n - 1) q (hw (n - 1))
    simp only [sub_add_cancel] at h
    exact h.symm.trans hn

/-- Transfer products at real energies and real potentials have real entries. -/
theorem blockProduct_im_zero (E : ℝ) (w : ℤ → ℝ) (m : ℤ) (q : ℕ)
    (i j : Fin 2) :
    (blockProduct (E : ℂ) (fun n => (w n : ℂ)) m q i j).im = 0 := by
  induction q generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [blockProduct]
  | succ q ih =>
    fin_cases i <;> fin_cases j <;>
      simp [blockProduct, oneStep, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.mul_im, ih]

/-- The discriminant of a real potential at a real energy is real-valued. -/
theorem discriminant_im_zero (E : ℝ) (w : ℤ → ℝ) (q : ℕ) :
    (discriminant (E : ℂ) (fun n => (w n : ℂ)) q).im = 0 := by
  simp [discriminant, monodromy, Matrix.trace_fin_two, blockProduct_im_zero]

/-- A real periodic recurrence has a unit-phase multiplier exactly in its trace strip. -/
theorem exists_phase_multiplier_iff_abs_discriminant_le (E : ℝ) (w : ℤ → ℝ) (q : ℕ) :
    (∃ φ : ℝ, φ ∈ Set.Icc 0 Real.pi ∧
      IsMultiplier (E : ℂ) (fun n => (w n : ℂ)) q
        (Complex.exp ((φ : ℂ) * Complex.I))) ↔
      |(discriminant (E : ℂ) (fun n => (w n : ℂ)) q).re| ≤ 2 := by
  constructor
  · rintro ⟨φ, _, hφ⟩
    have h := (isMultiplier_exp_iff _ _ _ _).mp hφ
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re] at hre
    rw [hre, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    nlinarith [Real.abs_cos_le_one φ]
  · intro h
    have hb := abs_le.mp h
    have hmem : (discriminant (E : ℂ) (fun n => (w n : ℂ)) q).re / 2 ∈
        Set.Icc (-1 : ℝ) 1 := by
      constructor <;> linarith
    obtain ⟨φ, hφ, hcos⟩ := Real.surjOn_cos hmem
    refine ⟨φ, hφ, (isMultiplier_exp_iff _ _ _ _).mpr ?_⟩
    apply Complex.ext
    · simp only [Complex.ofReal_re]
      linarith
    · simp only [Complex.ofReal_im, discriminant_im_zero]

/-- The trace strip is equivalently characterized by a nonzero Bloch solution. -/
theorem exists_phase_bloch_iff_abs_discriminant_le (E : ℝ) (w : ℤ → ℝ) (q : ℕ)
    (hw : ∀ n : ℤ, w (n + q) = w n) :
    (∃ φ : ℝ, φ ∈ Set.Icc 0 Real.pi ∧ ∃ u : ℤ → ℂ,
      IsBlochSolution (E : ℂ) (fun n => (w n : ℂ)) q
        (Complex.exp ((φ : ℂ) * Complex.I)) u) ↔
      |(discriminant (E : ℂ) (fun n => (w n : ℂ)) q).re| ≤ 2 := by
  have hperiod : ∀ n : ℤ, (w (n + q) : ℂ) = (w n : ℂ) := fun n => congrArg Complex.ofReal (hw n)
  simp_rw [← isMultiplier_iff_exists_bloch (E : ℂ) (fun n => (w n : ℂ)) q _ hperiod]
  exact exists_phase_multiplier_iff_abs_discriminant_le E w q

end AubryAndre.Periodic
