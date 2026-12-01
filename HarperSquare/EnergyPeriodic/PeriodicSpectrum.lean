import HarperSquare.EnergyPeriodic.BlochSpectrum

/-!
# The periodic discriminant bounds the actual real spectrum

Lifts the finite transfer recurrence to bounded operators on pairs of `ℓ²` states, so that the
one-period transfer block's Cayley–Hamilton identity becomes an operator identity whose residual
factors through the true spectral residual `almostMathieu - E`. This bounds the periodic
discriminant, evaluated at any genuine spectral energy, by `2` in operator norm: an energy with a
larger discriminant would admit approximate eigenvectors with residual small enough to contradict
the bound. Combined with the converse membership criterion, this identifies the actual real
spectrum with the periodic discriminant strip, both for a general period and for the rational
frequency `p / q`.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ComplexConjugate
open MeasureTheory Matrix

namespace AubryAndre
namespace PeriodicSpectrum

/-- A pair of `ℓ²` states, holding two adjacent shifted copies of a vector. -/
abbrev PairState := State × State

/-- Two adjacent shifted copies of a vector. -/
def pairedShift (k : ℤ) : State →L[ℂ] PairState :=
  (shift k).prod (shift (k - 1))

/-- A paired shift's two components are the two individual shifts. -/
@[simp] theorem pairedShift_apply (k : ℤ) (u : State) :
    pairedShift k u = (shift k u, shift (k - 1) u) := rfl

/-- A paired shift preserves norm, since each of its two components does. -/
theorem pairedShift_norm (k : ℤ) (u : State) : ‖pairedShift k u‖ = ‖u‖ := by
  rw [pairedShift_apply, Prod.norm_def]
  change max ‖shiftLinear k u‖ ‖shiftLinear (k - 1) u‖ = ‖u‖
  rw [shiftLinear_norm, shiftLinear_norm, max_self]

/-- Evaluation of the two components of a Hilbert-space state. -/
def evaluatePair (v : PairState) (n : ℤ) : Fin 2 → ℂ := ![v.1 n, v.2 n]

/-- The zero pair evaluates to zero at every site. -/
@[simp] theorem evaluatePair_zero (n : ℤ) : evaluatePair 0 n = 0 := by
  ext i
  fin_cases i <;> rfl

/-- A pair is determined by its evaluation at every site. -/
theorem evaluatePair_ext {v w : PairState}
    (h : ∀ n, evaluatePair v n = evaluatePair w n) : v = w := by
  apply Prod.ext
  · ext n
    exact congrFun (h n) 0
  · ext n
    exact congrFun (h n) 1

/-- The transfer step acts pointwise on a pair of ℓ² vectors. -/
def transferStep (α lam θ : ℝ) (E : ℂ) (k : ℤ) : PairState →L[ℂ] PairState :=
  ((E • ContinuousLinearMap.fst ℂ State State -
      (potentialOperator α lam (θ + α * k)).comp (ContinuousLinearMap.fst ℂ State State)) -
      ContinuousLinearMap.snd ℂ State State).prod (ContinuousLinearMap.fst ℂ State State)

/-- The transfer step's action on evaluated pairs is the finite transfer one-step matrix. -/
theorem evaluatePair_transferStep (α lam θ : ℝ) (E : ℂ) (k : ℤ)
    (v : PairState) (n : ℤ) :
    evaluatePair (transferStep α lam θ E k v) n =
      Transfer.oneStep E (potential α lam θ (n + k)) *ᵥ evaluatePair v n := by
  ext i
  fin_cases i <;>
    simp [evaluatePair, transferStep, Transfer.oneStep, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, potentialOperator, potential_translation, sub_mul, sub_eq_add_neg,
      lp.coeFn_add, _root_.add_apply, lp.coeFn_sub, _root_.sub_apply,
      lp.coeFn_neg, _root_.neg_apply, lp.coeFn_smul, _root_.smul_apply, smul_eq_mul]
  all_goals
    change E * v.1 n - (potential α lam (θ + α * k) n : ℂ) * v.1 n =
      (E + -(potential α lam (θ + α * k) n : ℂ)) * v.1 n
    ring

/-- A finite product of bounded transfer steps. -/
def transferBlock (α lam θ : ℝ) (E : ℂ) (m : ℤ) : ℕ → PairState →L[ℂ] PairState
  | 0 => ContinuousLinearMap.id ℂ PairState
  | q + 1 => (transferStep α lam θ E (m + q)).comp (transferBlock α lam θ E m q)

/-- The transfer block's action on evaluated pairs is the finite transfer block product. -/
theorem evaluatePair_transferBlock (α lam θ : ℝ) (E : ℂ) (m : ℤ)
    (q : ℕ) (v : PairState) (n : ℤ) :
    evaluatePair (transferBlock α lam θ E m q v) n =
      Transfer.blockProduct E (fun j => (potential α lam θ j : ℂ)) (n + m) q *ᵥ
        evaluatePair v n := by
  induction q with
  | zero => simp [transferBlock, Transfer.blockProduct]
  | succ q ih =>
    simp only [transferBlock, ContinuousLinearMap.comp_apply, evaluatePair_transferStep,
      Transfer.blockProduct, Matrix.mulVec_mulVec]
    rw [ih]
    simp only [add_assoc, Matrix.mulVec_mulVec]

/-- For periodic coefficients, a full period translates the lifted transfer product identically. -/
theorem transferBlock_periodic (α lam θ : ℝ) (E : ℂ) (q : ℕ)
    (hperiod : ∀ n : ℤ, potential α lam θ (n + q) = potential α lam θ n)
    (m : ℤ) (r : ℕ) :
    transferBlock α lam θ E (m + q) r = transferBlock α lam θ E m r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [transferBlock, ih]
    have hstep : transferStep α lam θ E (m + (q : ℤ) + r) =
        transferStep α lam θ E (m + r) := by
      apply ContinuousLinearMap.ext
      intro v
      apply evaluatePair_ext
      intro n
      rw [evaluatePair_transferStep, evaluatePair_transferStep]
      have heq : n + (m + (q : ℤ) + r) = (n + (m + r)) + q := by ring
      rw [heq, hperiod]
    rw [hstep]

/-- A two-by-two determinant-one matrix obeys its trace quadratic. -/
theorem matrix_trace_quadratic (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det = 1) :
    M * M - M.trace • M + 1 = 0 := by
  rw [Matrix.det_fin_two] at hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  all_goals first | (solve | ring) | linear_combination -hM

/-- Cayley–Hamilton holds for the actual lifted one-period operator. -/
theorem transferBlock_trace_quadratic (α lam θ : ℝ) (E : ℂ) (q : ℕ)
    (hperiod : ∀ n : ℤ, potential α lam θ (n + q) = potential α lam θ n) :
    (transferBlock α lam θ E 0 q).comp (transferBlock α lam θ E 0 q) -
      Periodic.discriminant E (fun n => (potential α lam θ n : ℂ)) q •
        transferBlock α lam θ E 0 q + ContinuousLinearMap.id ℂ PairState = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply evaluatePair_ext
  intro n
  have ht := Periodic.blockProduct_period_trace E
    (fun j => (potential α lam θ j : ℂ)) n q
    (fun j => congrArg (fun x : ℝ => (x : ℂ)) (hperiod j))
  have hm := matrix_trace_quadratic
    (Transfer.blockProduct E (fun j => (potential α lam θ j : ℂ)) n q)
    (Transfer.blockProduct_det E (fun j => (potential α lam θ j : ℂ)) n q)
  have hv := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M *ᵥ evaluatePair v n) hm
  rw [ht] at hv
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec] at hv
  have hev : ∀ (v w : PairState) (c : ℂ),
      evaluatePair (v - c • w) n = evaluatePair v n - c • evaluatePair w n := by
    intro v w c
    ext i
    fin_cases i <;> rfl
  have hea : ∀ v w : PairState, evaluatePair (v + w) n = evaluatePair v n + evaluatePair w n := by
    intro v w
    ext i
    fin_cases i <;> rfl
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, _root_.zero_apply, hea, hev,
    evaluatePair_transferBlock, add_zero]
  simpa only [evaluatePair_zero] using hv

/-- The operator whose norm measures failure of the eigenvalue equation. -/
def residualOperator (α lam θ : ℝ) (E : ℂ) : State →L[ℂ] State :=
  almostMathieu α lam θ - E • ContinuousLinearMap.id ℂ State

/-- The residual operator's value is the true eigenvalue-equation defect. -/
@[simp] theorem residualOperator_apply (α lam θ : ℝ) (E : ℂ) (u : State) :
    residualOperator α lam θ E u = almostMathieu α lam θ u - E • u := rfl

/-- Injection of the local forcing term into the transfer recurrence. -/
def errorInjection (k : ℤ) : State →L[ℂ] PairState :=
  (shift k).prod (0 : State →L[ℂ] State)

/-- The inhomogeneous transfer recurrence is an identity of bounded operators. -/
theorem pairedShift_step (α lam θ : ℝ) (E : ℂ) (k : ℤ) :
    pairedShift (k + 1) = (transferStep α lam θ E k).comp (pairedShift k) +
      (errorInjection k).comp (residualOperator α lam θ E) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Prod.ext
  · change shift (k + 1) u =
      (E • shift k u - potentialOperator α lam (θ + α * k) (shift k u) -
        shift (k - 1) u) + shift k (almostMathieu α lam θ u - E • u)
    ext n
    simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, shift_apply]
    have hnext : n + (k + 1) = n + k + 1 := by ring
    have hprev : n + (k - 1) = n + k - 1 := by ring
    rw [hnext, hprev]
    simp [potentialOperator, almostMathieu_apply, potential_translation,
      sub_eq_add_neg, add_assoc, smul_eq_mul, multiplier_apply]
    ring
  · simp [transferStep, errorInjection]

/-- Every finite transfer-propagation error factors through the true residual. -/
theorem pairedShift_propagation (α lam θ : ℝ) (E : ℂ) (m : ℤ) (q : ℕ) :
    ∃ R : State →L[ℂ] PairState,
      pairedShift (m + q) = (transferBlock α lam θ E m q).comp (pairedShift m) +
        R.comp (residualOperator α lam θ E) := by
  induction q with
  | zero => exact ⟨0, by simp [transferBlock]⟩
  | succ q ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨(transferStep α lam θ E (m + q)).comp R + errorInjection (m + q), ?_⟩
    have hi : m + ((q + 1 : ℕ) : ℤ) = (m + (q : ℤ)) + 1 := by omega
    rw [hi, pairedShift_step α lam θ E (m + q), hR]
    simp [transferBlock, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_assoc, add_assoc]

/-- The discriminant identity for two full periods has a bounded residual factor. -/
theorem pairedShift_discriminant_factorization (α lam θ : ℝ) (E : ℂ) (q : ℕ)
    (hperiod : ∀ n : ℤ, potential α lam θ (n + q) = potential α lam θ n) :
    ∃ W : State →L[ℂ] PairState,
      pairedShift ((q : ℤ) + q) -
          Periodic.discriminant E (fun n => (potential α lam θ n : ℂ)) q • pairedShift q +
          pairedShift 0 = W.comp (residualOperator α lam θ E) := by
  let B := transferBlock α lam θ E 0 q
  let D := Periodic.discriminant E (fun n => (potential α lam θ n : ℂ)) q
  obtain ⟨R₀, h₀⟩ := pairedShift_propagation α lam θ E 0 q
  obtain ⟨R₁, h₁⟩ := pairedShift_propagation α lam θ E (q : ℤ) q
  simp only [zero_add] at h₀
  have hB : transferBlock α lam θ E (q : ℤ) q = B := by
    simpa [B] using transferBlock_periodic α lam θ E q hperiod 0 q
  rw [hB] at h₁
  have hquad : B.comp B - D • B + ContinuousLinearMap.id ℂ PairState = 0 :=
    transferBlock_trace_quadratic α lam θ E q hperiod
  refine ⟨B.comp R₀ + R₁ - D • R₀, ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  have h₀u := congrArg (fun T : State →L[ℂ] PairState => T u) h₀
  have h₁u := congrArg (fun T : State →L[ℂ] PairState => T u) h₁
  have hQu := congrArg (fun T : PairState →L[ℂ] PairState => T (pairedShift 0 u)) hquad
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply] at h₀u h₁u hQu ⊢
  change pairedShift (↑q + ↑q) u - D • pairedShift (↑q) u + pairedShift 0 u = _
  change pairedShift (↑q) u = B (pairedShift 0 u) + R₀ (residualOperator α lam θ E u) at h₀u
  rw [h₁u, h₀u]
  simp only [map_add, smul_add]
  calc
    _ = (B (B (pairedShift 0 u)) - D • B (pairedShift 0 u) + pairedShift 0 u) +
        (B (R₀ (residualOperator α lam θ E u)) + R₁ (residualOperator α lam θ E u) -
          D • R₀ (residualOperator α lam θ E u)) := by abel
    _ = _ := by rw [hQu, zero_add]

/-- The finite propagation identity controls the discriminant by the residual. -/
theorem discriminant_residual_bound (α lam θ : ℝ) (E : ℂ) (q : ℕ)
    (hperiod : ∀ n : ℤ, potential α lam θ (n + q) = potential α lam θ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : State,
      ‖Periodic.discriminant E (fun n => (potential α lam θ n : ℂ)) q‖ * ‖u‖ ≤
        2 * ‖u‖ + C * ‖almostMathieu α lam θ u - E • u‖ := by
  obtain ⟨W, hW⟩ := pairedShift_discriminant_factorization α lam θ E q hperiod
  refine ⟨‖W‖, norm_nonneg W, ?_⟩
  intro u
  let D := Periodic.discriminant E (fun n => (potential α lam θ n : ℂ)) q
  have hu := congrArg (fun T : State →L[ℂ] PairState => T u) hW
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply] at hu
  have heq : D • pairedShift q u = pairedShift ((q : ℤ) + q) u + pairedShift 0 u -
      W (residualOperator α lam θ E u) := by
    rw [← hu]
    change D • pairedShift q u = pairedShift ((q : ℤ) + q) u + pairedShift 0 u -
      (pairedShift ((q : ℤ) + q) u - D • pairedShift q u + pairedShift 0 u)
    abel
  calc
    _ = ‖D • pairedShift q u‖ := by rw [norm_smul, pairedShift_norm]
    _ = ‖pairedShift ((q : ℤ) + q) u + pairedShift 0 u -
        W (residualOperator α lam θ E u)‖ := congrArg norm heq
    _ ≤ ‖pairedShift ((q : ℤ) + q) u‖ + ‖pairedShift 0 u‖ +
        ‖W (residualOperator α lam θ E u)‖ :=
      (norm_sub_le _ _).trans (by
        have h := norm_add_le (pairedShift ((q : ℤ) + q) u) (pairedShift 0 u)
        linarith)
    _ ≤ 2 * ‖u‖ + ‖W‖ * ‖almostMathieu α lam θ u - E • u‖ := by
      rw [pairedShift_norm, pairedShift_norm, ← two_mul]
      have h : ‖W (residualOperator α lam θ E u)‖ ≤
          ‖W‖ * ‖almostMathieu α lam θ u - E • u‖ := by
        simpa only [residualOperator_apply] using W.le_opNorm (residualOperator α lam θ E u)
      linarith

/-- A genuine spectral energy must belong to the periodic discriminant strip. -/
theorem discriminant_norm_le_of_mem_realSpectrum (α lam θ E : ℝ) (q : ℕ)
    (hperiod : ∀ n : ℤ, potential α lam θ (n + q) = potential α lam θ n)
    (hE : E ∈ realSpectrum α lam θ) :
    ‖Periodic.discriminant (E : ℂ) (fun n => (potential α lam θ n : ℂ)) q‖ ≤ 2 := by
  obtain ⟨C, hC, hbound⟩ := discriminant_residual_bound α lam θ E q hperiod
  by_contra hnot
  have hD : 0 < ‖Periodic.discriminant (E : ℂ)
      (fun n => (potential α lam θ n : ℂ)) q‖ - 2 := by linarith
  let ε := (‖Periodic.discriminant (E : ℂ)
    (fun n => (potential α lam θ n : ℂ)) q‖ - 2) / (C + 1)
  have hε : 0 < ε := div_pos hD (by linarith)
  obtain ⟨u, hnorm, hres⟩ := exists_unit_approximate_eigenvector
    (almostMathieu α lam θ) (almostMathieu_selfAdjoint α lam θ) E hE ε hε
  have hb := hbound u
  rw [hnorm, mul_one, mul_one] at hb
  have hmul : (C + 1) * ‖almostMathieu α lam θ u - (E : ℂ) • u‖ <
      ‖Periodic.discriminant (E : ℂ) (fun n => (potential α lam θ n : ℂ)) q‖ - 2 := by
    exact (lt_div_iff₀' (by linarith : 0 < C + 1)).mp hres
  nlinarith [norm_nonneg (almostMathieu α lam θ u - (E : ℂ) • u)]

end PeriodicSpectrum

/-- Exact periodic spectral criterion for the actual almost Mathieu operator. -/
theorem realSpectrum_eq_discriminant_strip (α lam θ : ℝ) (q : ℕ) (hq : 0 < q)
    (hperiod : ∀ n : ℤ, potential α lam θ (n + q) = potential α lam θ n) :
    realSpectrum α lam θ =
      {E : ℝ | |(Periodic.discriminant (E : ℂ)
        (fun n => (potential α lam θ n : ℂ)) q).re| ≤ 2} := by
  apply Set.Subset.antisymm
  · intro E hE
    exact (Complex.abs_re_le_norm _).trans
      (PeriodicSpectrum.discriminant_norm_le_of_mem_realSpectrum α lam θ E q hperiod hE)
  · intro E hE
    exact mem_realSpectrum_of_discriminant_le α lam θ E q hq hperiod hE

end AubryAndre
