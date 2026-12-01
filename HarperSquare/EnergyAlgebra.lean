import HarperSquare.Core
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

noncomputable section
open Matrix Polynomial
namespace HarperSquare

/-- Reduced flux makes the magnetic phase primitive, including zero flux. -/
theorem omega_primitive (f : Flux) : IsPrimitiveRoot (omega f) f.q := by
  convert Complex.isPrimitiveRoot_exp_of_coprime f.p f.q (Nat.ne_of_gt f.q_pos)
    f.reduced using 1
  unfold omega phase frequency
  congr 1
  push_cast
  ring

theorem omega_ne_zero (f : Flux) : omega f ≠ 0 := Complex.exp_ne_zero _

/-- Alternating site signs implement the bipartition of the open path. -/
def siteSigns (f : Flux) : Matrix (Fin f.q) (Fin f.q) ℝ :=
  diagonal (fun j => (-1:ℝ)^j.val)

theorem siteSigns_square (f : Flux) : siteSigns f * siteSigns f = 1 := by
  rw [siteSigns, diagonal_mul_diagonal]
  ext j m
  simp [← pow_add, ← two_mul, pow_mul]

theorem openPath_signs (f : Flux) :
    siteSigns f * openPath f * siteSigns f = -openPath f := by
  ext j m
  change (siteSigns f * openPath f * siteSigns f) j m = -(openPath f j m)
  simp only [siteSigns, diagonal_mul, mul_diagonal, openPath]
  split_ifs with h₁ h₂
  · rw [h₁, pow_succ]
    have h : (-1:ℝ)^j.val * (-1:ℝ)^j.val = 1 := by
      simp [← pow_add, ← two_mul, pow_mul]
    linear_combination h * (-chord f (j.val+1))
  · rw [h₂, pow_succ]
    have h : (-1:ℝ)^m.val * (-1:ℝ)^m.val = 1 := by
      simp [← pow_add, ← two_mul, pow_mul]
    linear_combination h * (-chord f (m.val+1))
  · simp

theorem path_charpoly_neg (f : Flux) : (-openPath f).charpoly = P f := by
  rw [← openPath_signs, charpoly_mul_comm, ← mul_assoc, siteSigns_square, one_mul]
  rfl

theorem east_west : east * west = 1 := by
  ext v s
  simp [east, west, Module.End.mul_apply]
theorem openPath_hermitian (f : Flux) : (openPath f).IsHermitian := by
  ext i j
  change openPath f j i = openPath f i j
  simp only [openPath]
  split_ifs <;> first | rfl | omega

end HarperSquare
