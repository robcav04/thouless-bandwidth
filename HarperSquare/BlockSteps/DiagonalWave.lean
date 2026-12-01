import HarperSquare.EnergyAlgebra

/-! Section 2, the diagonal-gauge paragraph before Lemma 2.2.
The integer-lattice substitution is made before passing to finite fibres. -/
noncomputable section
open scoped ComplexConjugate
namespace HarperSquare.BlockSteps

def triangle (m : ℤ) : ℤ := m * (m-1) / 2

theorem triangle_succ (m : ℤ) : triangle (m+1) = triangle m + m := by
  unfold triangle
  have h : (m+1)*(m+1-1) = m*(m-1)+m*2 := by ring
  rw [h, Int.add_mul_ediv_right _ _ (by decide : (2:ℤ) ≠ 0)]

/-- The printed wave, with formal amplitudes on all integer diagonal sites. -/
def diagonalWave (f : Flux) (Y : ℂ) (a : ℤ → ℂ) : Amplitudes :=
  fun s => Y ^ s.2 * omega f ^ triangle s.2 * a (s.1+s.2)

/-- Section 2: substituting the wave into the east hop. -/
theorem diagonalWave_east (f : Flux) (Y : ℂ) (a : ℤ → ℂ) (n m : ℤ) :
    east (diagonalWave f Y a) (n,m) =
      Y^m * omega f ^ triangle m * a (n+m+1) := by
  change Y^m * omega f ^ triangle m * a (n+1+m) = _
  rw [show n+1+m = n+m+1 by ring]

/-- Section 2: the north hop gives Y_j = omega^j Y. -/
theorem diagonalWave_north (f : Flux) (Y : ℂ) (hY : Y ≠ 0)
    (a : ℤ → ℂ) (n m : ℤ) :
    north f (diagonalWave f Y a) (n,m) =
      Y^m * omega f ^ triangle m * (omega f ^ (n+m)*Y) * a (n+m+1) := by
  change omega f ^ n * (Y^(m+1) * omega f ^ triangle (m+1) * a (n+(m+1))) = _
  rw [show n+(m+1) = n+m+1 by ring]
  simp only [triangle_succ, zpow_add₀ hY, zpow_add₀ (omega_ne_zero f), zpow_one]
  ring

/-- Section 2: the magnetic anti-diagonal translation has multiplier Y. -/
theorem diagonalWave_antidiagonal (f : Flux) (Y : ℂ) (hY : Y ≠ 0)
    (a : ℤ → ℂ) (n m : ℤ) :
    omega f ^ (-m) * diagonalWave f Y a (n-1,m+1) =
      Y * diagonalWave f Y a (n,m) := by
  have he : n-1+(m+1) = n+m := by ring
  simp only [diagonalWave, triangle_succ, he, zpow_add₀ hY,
    zpow_add₀ (omega_ne_zero f), zpow_one, _root_.zpow_neg]
  field_simp [zpow_ne_zero _ (omega_ne_zero f)]
  <;> ring

/-- The closing condition f(j+q)=X_U f(j) is inherited by the wave. -/
theorem diagonalWave_closing (f : Flux) (Y XU : ℂ) (a : ℤ → ℂ)
    (ha : ∀ j, a (j+f.q) = XU*a j) (n m : ℤ) :
    diagonalWave f Y a (n+f.q,m) = XU * diagonalWave f Y a (n,m) := by
  have he : n+(f.q:ℤ)+m = n+m+f.q := by ring
  simp only [diagonalWave, he, ha]
  ring

end HarperSquare.BlockSteps
