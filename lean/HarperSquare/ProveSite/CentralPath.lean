import HarperSquare.BlockSteps.CentralRolle
import HarperSquare.ProveSite.StrictPath
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Algebra.Polynomial.Div

/-! Lemma 2.2, Step 4: the central gap has a unique simple critical point.
Its positive height and zero endpoints force a maximum. Parity then leaves
only the quadratic term before the fourth-order polynomial remainder. -/
noncomputable section
open scoped Topology
open Polynomial Filter Set Asymptotics
namespace HarperSquare.ProveSite

theorem chi_square (f : Flux) (hq : Even f.q) : chi f ^ 2 = 1 := by
  exact BlockSteps.chi_square f hq

theorem path_even (f : Flux) (hq : Even f.q) : (P f).comp (-X) = P f := by
  apply Polynomial.funext
  intro E
  simp [(prop1_polynomial f).2.2, hq.neg_one_pow]

theorem path_even_first (f : Flux) (hq : Even f.q) :
    (P f).derivative.eval 0 = 0 := by
  exact BlockSteps.path_even_first f (path_even f hq)

/-- The adjacent roots enclosing zero have no other critical point.
The exhaustion and simplicity here are exactly the Rolle count in Step 3. -/
theorem central_gap (f : Flux) (hq : Even f.q) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (P f).eval a = 0 ∧ (P f).eval b = 0 ∧
      (∀ y ∈ Ioo a b, (P f).derivative.eval y = 0 → y = 0) ∧
      (P f).derivative.derivative.eval 0 ≠ 0 := by
  exact BlockSteps.central_gap f (path_even f hq) (prop1_polynomial f).2.1
    (path_centre_simple f)

theorem central_second_neg (f : Flux) (hq : Even f.q) :
    chi f*(P f).derivative.derivative.eval 0 < 0 := by
  exact BlockSteps.central_second_neg f hq (path_even f hq)
    (prop1_polynomial f).2.1 (path_centre_simple f)

/-- Evenness removes the odd coefficients in the central expansion. -/
theorem even_path_odd_coeff (f : Flux) (hq : Even f.q) (n : ℕ) (hn : Odd n) :
    (P f).coeff n = 0 := by
  have he : (P f).comp (C (-1)*X) = P f := by simpa using path_even f hq
  have hc := congrArg (fun p : ℝ[X] => p.coeff n) he
  simp only [comp_C_mul_X_coeff,hn.neg_one_pow,mul_neg_one] at hc
  linarith

/-- The polynomial quotient after the fourth-order zero is locally bounded. -/
theorem central_fourth_remainder (f : Flux) (hq : Even f.q) :
    IsBigO (𝓝 (0:ℝ))
      (fun E => 1-chi f*(P f).eval E/4 + chi f*(P f).derivative.derivative.eval 0/8*E^2)
      (fun E => E^4) := by
  let Q : ℝ[X] := 1 - C (chi f/4)*P f +
    C (chi f*(P f).derivative.derivative.eval 0/8)*X^2
  have h1 := even_path_odd_coeff f hq 1 (by decide)
  have h3 := even_path_odd_coeff f hq 3 (by decide)
  have h2 : (P f).derivative.derivative.eval 0 = 2*(P f).coeff 2 := by
    simp [← coeff_zero_eq_eval_zero,coeff_derivative]
    ring
  have hd : X^4 ∣ Q := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    interval_cases d
    · rw [Polynomial.coeff_zero_eq_eval_zero]
      simp only [Q,eval_add,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X,
        zero_pow (by decide : 2≠0),mul_zero,add_zero,FoldProofs.central_value f hq]
      nlinarith [chi_square f hq]
    · simp [Q,h1,Polynomial.coeff_one]
    · simp [Q,Polynomial.coeff_one]
      linear_combination (chi f/8)*h2
    · simp [Q,h3,Polynomial.coeff_one]
  obtain ⟨A,hA⟩ := hd
  have he : (fun E : ℝ => 1-chi f*(P f).eval E/4 +
      chi f*(P f).derivative.derivative.eval 0/8*E^2) =
      (fun E => E^4*A.eval E) := by
    funext E
    have hh := congrArg (fun p : ℝ[X] => p.eval E) hA
    simpa [Q,div_mul_eq_mul_div,mul_div_assoc] using hh
  rw [he]
  have hb := (A.continuous.continuousAt (x := (0:ℝ))).tendsto.isBigO_one ℝ
  simpa only [mul_one] using (isBigO_refl (fun E : ℝ => E^4) (𝓝 (0:ℝ))).mul hb

end HarperSquare.ProveSite
