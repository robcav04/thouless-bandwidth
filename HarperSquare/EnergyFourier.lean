import HarperSquare.EnergyBloch
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
open scoped ComplexConjugate Kronecker
open Matrix Polynomial
namespace HarperSquare

theorem energy_phase_add (a b : ℝ) : phase (a+b)=phase a*phase b := by
  unfold phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem energy_phase_nat_mul (a : ℝ) (n : ℕ) : phase ((n:ℝ)*a)=phase a^n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem blockU_mulVec (f : Flux) (hq : 2 ≤ f.q) (a : ℝ) (v : Fin f.q → ℂ) (j : Fin f.q) :
    (blockU f a *ᵥ v) j = AubryAndre.Fibre.rightHop f.q hq (phase a) v j := by
  simp only [mulVec, dotProduct, blockU_rightHop f hq]
  unfold AubryAndre.Fibre.rightHop
  split <;> simp [Pi.single_apply, ite_mul, mul_ite, Finset.mul_sum, mul_assoc]

theorem blockU_conjTranspose_mulVec (f : Flux) (hq : 2 ≤ f.q) (a : ℝ)
    (v : Fin f.q → ℂ) (j : Fin f.q) :
    ((blockU f a).conjTranspose *ᵥ v) j =
      AubryAndre.Fibre.leftHop f.q hq (phase a) v j := by
  simp only [mulVec, dotProduct, blockU_leftHop f hq]
  unfold AubryAndre.Fibre.leftHop
  split <;> simp [Pi.single_apply, ite_mul, mul_ite, Finset.mul_sum, mul_assoc]

/-- The q north Fourier labels over a fixed whole-period north phase. -/
def northEigenvalue (f : Flux) (b : ℝ) (k : Fin f.q) : ℂ :=
  phase (b/f.q)*omega f^k.val

theorem northEigenvalue_ne_zero (f : Flux) (b : ℝ) (k : Fin f.q) :
    northEigenvalue f b k ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (omega_ne_zero f))

theorem northEigenvalue_pow (f : Flux) (b : ℝ) (k : Fin f.q) :
    northEigenvalue f b k^f.q = phase b := by
  rw [northEigenvalue, mul_pow, ← pow_mul, mul_comm k.val f.q, pow_mul,
    (omega_primitive f).pow_eq_one, one_pow, mul_one,
    ← energy_phase_nat_mul]
  congr 1
  exact mul_div_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt f.q_pos)

theorem northEigenvalue_injective (f : Flux) (b : ℝ) :
    Function.Injective (northEigenvalue f b) := by
  intro i j hij
  have hp : omega f^i.val=omega f^j.val :=
    mul_left_cancel₀ (Complex.exp_ne_zero _) hij
  exact Fin.ext ((omega_primitive f).pow_inj i.isLt j.isLt hp)

def northFourierMatrix (f : Flux) (b : ℝ) : Block f :=
  (Matrix.vandermonde (northEigenvalue f b)).transpose

theorem northFourierMatrix_det_ne_zero (f : Flux) (b : ℝ) :
    (northFourierMatrix f b).det ≠ 0 := by
  rw [northFourierMatrix, det_transpose, det_vandermonde_ne_zero_iff]
  exact northEigenvalue_injective f b

/-- North shift diagonalization in the Fourier basis, with the physical seam. -/
theorem northFourier_forward (f : Flux) (hq : 2 ≤ f.q) (b : ℝ) :
    blockU f b * northFourierMatrix f b =
      northFourierMatrix f b * Matrix.diagonal (northEigenvalue f b) := by
  ext i k
  change (blockU f b *ᵥ (fun j => northEigenvalue f b k^j.val)) i = _
  rw [blockU_mulVec f hq]
  simp only [Matrix.mul_diagonal, northFourierMatrix, transpose_apply, vandermonde_apply]
  unfold AubryAndre.Fibre.rightHop
  split
  · simp [pow_succ, mul_comm]
  · rename_i hi
    have hlast : i.val+1=f.q := by omega
    simp only [AubryAndre.Fibre.firstSite, pow_zero, mul_one]
    rw [← northEigenvalue_pow f b k, ← pow_succ, hlast]

theorem northFourier_backward (f : Flux) (hq : 2 ≤ f.q) (b : ℝ) :
    (blockU f b).conjTranspose * northFourierMatrix f b =
      northFourierMatrix f b * Matrix.diagonal (fun k => (northEigenvalue f b k)⁻¹) := by
  ext i k
  change ((blockU f b).conjTranspose *ᵥ (fun j => northEigenvalue f b k^j.val)) i = _
  rw [blockU_conjTranspose_mulVec f hq]
  simp only [Matrix.mul_diagonal, northFourierMatrix, transpose_apply, vandermonde_apply]
  unfold AubryAndre.Fibre.leftHop
  split
  · rename_i hi
    simp only []
    have he : i.val-1+1=i.val := by omega
    rw [← he, pow_succ]
    field_simp [northEigenvalue_ne_zero f b k]
    simp
  · rename_i hi
    have hi0 : i.val=0 := by omega
    simp only [AubryAndre.Fibre.lastSite, hi0, pow_zero, one_mul]
    have hp := northEigenvalue_pow f b k
    have hq : f.q-1+1=f.q := Nat.sub_add_cancel f.q_pos
    rw [← hp, ← hq, pow_succ]
    field_simp [northEigenvalue_ne_zero f b k]
    simp

/-! The axial clock definitions belong to the elementary magnetic block.
They are kept below the phase identities so the direct determinant can use
those existing declarations without importing a completed Chambers formula. -/
def northClock (f : Flux) : Block f := Matrix.diagonal fun j => omega f^j.val

theorem blockV_clock (f : Flux) (c : ℝ) : blockV f c=phase c • northClock f := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [blockV, northClock, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rw [energy_phase_add]
    have he : phase (2*Real.pi*frequency f*(i.val:ℝ))=omega f^i.val := by
      rw [mul_comm (2*Real.pi*frequency f), energy_phase_nat_mul]
      rfl
    rw [he, mul_comm]
  · simp [blockV, northClock, diagonal_apply_ne _ hij, hij]

end HarperSquare
