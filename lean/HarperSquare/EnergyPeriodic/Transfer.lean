import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Elementary transfer-matrix results for the almost Mathieu operator

This file formalizes the recurrence, the transfer matrix and the block
determinants of the almost Mathieu operator.  The recurrence results allow
arbitrary complex potentials.  They do not assert the spectral measure formula.
-/

noncomputable section

namespace AubryAndre.Transfer

open Matrix

/-- The almost Mathieu potential, with the phase measured in turns. -/
noncomputable def potential (lam α θ : ℝ) (n : ℤ) : ℝ :=
  2 * lam * Real.cos (2 * Real.pi * (α * n + θ))

/-- The formal second-order eigenvalue recurrence.  No summability is assumed. -/
def IsSolution (E : ℂ) (w u : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, u (n + 1) = (E - w n) * u n - u (n - 1)

/-- The one-step transfer matrix. -/
def oneStep (E t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![E - t, -1; 1, 0]

/-- A state contains the two consecutive values needed by the recurrence. -/
def state (u : ℤ → ℂ) (n : ℤ) : Fin 2 → ℂ :=
  ![u n, u (n - 1)]

/-- The one-step transfer matrix has determinant `1`. -/
@[simp] theorem oneStep_det (E t : ℂ) : (oneStep E t).det = 1 := by
  simp [oneStep, Matrix.det_fin_two]

/-- The explicit inverse step, which reverses propagation across one site. -/
def inverseStep (E t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, E - t]

/-- The inverse step undoes the one-step transfer matrix on the right. -/
@[simp] theorem oneStep_mul_inverseStep (E t : ℂ) :
    oneStep E t * inverseStep E t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oneStep, inverseStep, Matrix.mul_apply, Fin.sum_univ_two]

/-- The inverse step undoes the one-step transfer matrix on the left. -/
@[simp] theorem inverseStep_mul_oneStep (E t : ℂ) :
    inverseStep E t * oneStep E t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oneStep, inverseStep, Matrix.mul_apply, Fin.sum_univ_two]

/-- The recurrence is equivalent to the one-step transfer identity on states. -/
theorem recurrence_iff_transfer (E : ℂ) (w u : ℤ → ℂ) :
    IsSolution E w u ↔
      ∀ n : ℤ, state u (n + 1) = oneStep E (w n) *ᵥ state u n := by
  constructor
  · intro h n
    ext i
    fin_cases i <;>
      simp [state, oneStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h n,
        sub_eq_add_neg]
  · intro h n
    have hn := congrFun (h n) 0
    simpa [state, oneStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg] using hn

/-- The recurrence runs backward exactly as it runs forward. -/
theorem solution_backward {E : ℂ} {w u : ℤ → ℂ}
    (hu : IsSolution E w u) (n : ℤ) :
    u (n - 1) = (E - w n) * u n - u (n + 1) := by
  rw [hu n]
  ring

private def advance (E : ℂ) (w : ℤ → ℂ) (n : ℤ) (p : ℂ × ℂ) : ℂ × ℂ :=
  ((E - w n) * p.1 - p.2, p.1)

private def retreat (E : ℂ) (w : ℤ → ℂ) (n : ℤ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2, (E - w (n - 1)) * p.2 - p.1)

private theorem advance_retreat (E : ℂ) (w : ℤ → ℂ) (n : ℤ) (p : ℂ × ℂ) :
    advance E w n (retreat E w (n + 1) p) = p := by
  ext <;> simp [advance, retreat]

private def initialValuePair (E : ℂ) (w : ℤ → ℂ) (n₀ : ℤ) (a b : ℂ) (n : ℤ) :
    ℂ × ℂ :=
  Int.inductionOn' n n₀ (a, b)
    (fun k _ p => advance E w k p) (fun k _ p => retreat E w k p)

private theorem initialValuePair_step (E : ℂ) (w : ℤ → ℂ)
    (n₀ : ℤ) (a b : ℂ) (n : ℤ) :
    initialValuePair E w n₀ a b (n + 1) =
      advance E w n (initialValuePair E w n₀ a b n) := by
  by_cases hn : n₀ ≤ n
  · exact Int.inductionOn'_add_one hn
  · have hn' : n + 1 ≤ n₀ := by omega
    have hs : initialValuePair E w n₀ a b ((n + 1) - 1) =
        retreat E w (n + 1) (initialValuePair E w n₀ a b (n + 1)) :=
      Int.inductionOn'_sub_one hn'
    simp only [add_sub_cancel_right] at hs
    rw [hs, advance_retreat]

private theorem initialValuePair_previous (E : ℂ) (w : ℤ → ℂ)
    (n₀ : ℤ) (a b : ℂ) (n : ℤ) :
    (initialValuePair E w n₀ a b n).2 =
      (initialValuePair E w n₀ a b (n - 1)).1 := by
  have hs := congrArg Prod.snd (initialValuePair_step E w n₀ a b (n - 1))
  simpa only [sub_add_cancel, advance] using hs

private theorem initialValuePair_base (E : ℂ) (w : ℤ → ℂ)
    (n₀ : ℤ) (a b : ℂ) : initialValuePair E w n₀ a b n₀ = (a, b) :=
  Int.inductionOn'_self

/-- Existence of a formal solution with arbitrary data at consecutive sites. -/
theorem solution_exists (E : ℂ) (w : ℤ → ℂ) (n₀ : ℤ) (a b : ℂ) :
    ∃ u : ℤ → ℂ, IsSolution E w u ∧ u n₀ = a ∧ u (n₀ - 1) = b := by
  refine ⟨fun n => (initialValuePair E w n₀ a b n).1, ?_, ?_, ?_⟩
  · intro n
    have hs := congrArg Prod.fst (initialValuePair_step E w n₀ a b n)
    simpa only [advance, initialValuePair_previous] using hs
  · change (initialValuePair E w n₀ a b n₀).1 = a
    rw [initialValuePair_base]
  · change (initialValuePair E w n₀ a b (n₀ - 1)).1 = b
    rw [← initialValuePair_previous, initialValuePair_base]

/-- Two solutions with equal values at two consecutive sites are equal everywhere. -/
theorem solution_ext {E : ℂ} {w u v : ℤ → ℂ}
    (hu : IsSolution E w u) (hv : IsSolution E w v)
    (n₀ : ℤ) (h₀ : u n₀ = v n₀) (h₁ : u (n₀ - 1) = v (n₀ - 1)) :
    u = v := by
  have hpair : ∀ n : ℤ, u n = v n ∧ u (n - 1) = v (n - 1) := by
    intro n
    refine Int.inductionOn' n n₀ ?_ ?_ ?_
    · exact ⟨h₀, h₁⟩
    · intro k _ hk
      constructor
      · rw [hu k, hv k, hk.1, hk.2]
      · simpa only [add_sub_cancel_right] using hk.1
    · intro k _ hk
      constructor
      · exact hk.2
      · rw [solution_backward hu (k - 1), solution_backward hv (k - 1), hk.2]
        simp only [sub_add_cancel]
        rw [hk.1]
  funext n
  exact (hpair n).1

/-- The zero sequence is always a formal solution. -/
theorem zero_isSolution (E : ℂ) (w : ℤ → ℂ) :
    IsSolution E w (fun _ => 0) := by
  intro n
  simp

/-- Two consecutive zeros force a formal solution to vanish identically. -/
theorem two_zeros {E : ℂ} {w u : ℤ → ℂ}
    (hu : IsSolution E w u) (n₀ : ℤ)
    (h₀ : u n₀ = 0) (h₁ : u (n₀ - 1) = 0) : u = fun _ => 0 :=
  solution_ext hu (zero_isSolution E w) n₀ h₀ h₁

/-- The product at sites `m, ..., m + k - 1`, with the earliest step on the right. -/
def blockProduct (E : ℂ) (w : ℤ → ℂ) (m : ℤ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | k + 1 => oneStep E (w (m + k)) * blockProduct E w m k

/-- The empty transfer block product is the identity. -/
@[simp] theorem blockProduct_zero (E : ℂ) (w : ℤ → ℂ) (m : ℤ) :
    blockProduct E w m 0 = 1 := rfl

/-- Every finite transfer block product has determinant `1`. -/
@[simp] theorem blockProduct_det (E : ℂ) (w : ℤ → ℂ) (m : ℤ) (k : ℕ) :
    (blockProduct E w m k).det = 1 := by
  induction k with
  | zero => simp [blockProduct]
  | succ k ih => simp [blockProduct, Matrix.det_mul, ih]

/-- A finite transfer block product propagates a solution's state forward. -/
theorem state_propagation {E : ℂ} {w u : ℤ → ℂ}
    (hu : IsSolution E w u) (m : ℤ) (k : ℕ) :
    state u (m + k) = blockProduct E w m k *ᵥ state u m := by
  induction k with
  | zero => simp [blockProduct]
  | succ k ih =>
    have hi : m + ((k + 1 : ℕ) : ℤ) = (m + k) + 1 := by omega
    rw [hi, (recurrence_iff_transfer E w u).mp hu (m + k), ih]
    exact Matrix.mulVec_mulVec _ _ _

/-- Concatenation of finite lattice transfer products. -/
theorem blockProduct_add (E : ℂ) (w : ℤ → ℂ) (m : ℤ) (k l : ℕ) :
    blockProduct E w m (k + l) =
      blockProduct E w (m + l) k * blockProduct E w m l := by
  induction k with
  | zero => simp [blockProduct]
  | succ k ih =>
    rw [Nat.succ_add, blockProduct, blockProduct, ih, Matrix.mul_assoc]
    have hi : m + ((k + l : ℕ) : ℤ) = (m + l) + k := by omega
    rw [hi]

end AubryAndre.Transfer
