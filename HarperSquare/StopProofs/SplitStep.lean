import HarperSquare.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
open Matrix
namespace HarperSquare.StopProofs

lemma phase_euler (a : ℝ) : phase a=(Real.cos a:ℂ)+(Real.sin a:ℂ)*Complex.I := by
  rw [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma split_coefficients (k : ℝ) :
    (1+phase (-k))/2 = phase (-k/2)*(Real.cos (k/2):ℂ) ∧
    (1-phase (-k))/2 = phase (-k/2)*((Real.sin (k/2):ℂ)*Complex.I) ∧
    (1+phase k)/2 = phase (k/2)*(Real.cos (k/2):ℂ) ∧
    (-1+phase k)/2 = phase (k/2)*((Real.sin (k/2):ℂ)*Complex.I) := by
  have hc : Real.cos k = 2*Real.cos (k/2)^2-1 := by
    have h := Real.cos_two_mul (k/2)
    convert h using 1 <;> congr 1 <;> ring
  have hs : Real.sin k = 2*Real.sin (k/2)*Real.cos (k/2) := by
    have h := Real.sin_two_mul (k/2)
    convert h using 1 <;> congr 1 <;> ring
  have ht := Real.sin_sq_add_cos_sq (k/2)
  constructor
  · apply Complex.ext <;> simp [phase_euler, -Complex.ofReal_cos, -Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, neg_div, hc, hs, pow_two] <;> nlinarith
  constructor
  · apply Complex.ext <;> simp [phase_euler, -Complex.ofReal_cos, -Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, neg_div, hc, hs, pow_two] <;> nlinarith
  constructor <;> apply Complex.ext <;>
    simp [phase_euler, -Complex.ofReal_cos, -Complex.ofReal_sin, hc, hs, pow_two] <;> nlinarith

lemma east_split (f : Flux) (A : Block f) (k : ℝ) :
    (1/2:ℂ) • (1+swap f A) + phase (-k) • ((1/2:ℂ) • (1-swap f A)) =
      phase (-k/2) • pulse f A k := by
  have h := split_coefficients k
  calc
    _ = ((1+phase (-k))/2) • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ) +
        ((1-phase (-k))/2) • swap f A := by module
    _ = _ := by rw [h.1, h.2.1]; simp [pulse, smul_add, smul_smul]

lemma north_split (f : Flux) (A : Block f) (k : ℝ) :
    (1/2:ℂ) • (1-swap f A) + phase k • ((1/2:ℂ) • (1+swap f A)) =
      phase (k/2) • pulse f A k := by
  have h := split_coefficients k
  calc
    _ = ((1+phase k)/2) • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ) +
        ((-1+phase k)/2) • swap f A := by module
    _ = _ := by rw [h.2.2.1, h.2.2.2]; simp [pulse, smul_add, smul_smul]

lemma half_phase_cancel (k : ℝ) : phase (-k/2)*phase (k/2)=1 := by
  rw [phase, phase, ← Complex.exp_add]
  have h : ((-k/2:ℝ):ℂ)*Complex.I+((k/2:ℝ):ℂ)*Complex.I=0 := by push_cast; ring
  rw [h, Complex.exp_zero]

end HarperSquare.StopProofs
