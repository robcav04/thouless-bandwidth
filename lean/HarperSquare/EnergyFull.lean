import HarperSquare.EnergyChambers
import HarperSquare.EnergyFourier
import HarperSquare.BlockSteps.NorthTranslation

noncomputable section
open scoped ComplexConjugate Kronecker
open Matrix Polynomial
namespace HarperSquare

def scalarHarper (f : Flux) (a : ℝ) (z : ℂ) : Block f :=
  blockU f a + z • northClock f + (blockU f a).conjTranspose +
    z⁻¹ • (northClock f).conjTranspose

theorem scalarHarper_phase (f : Flux) (a c : ℝ) : scalarHarper f a (phase c)=Hblock f a c := by
  rw [Hblock, blockV_clock, scalarHarper, conjTranspose_smul, Complex.star_def, phase_conj]

theorem northEigenvalue_phase (f : Flux) (b : ℝ) (k : Fin f.q) :
    northEigenvalue f b k = phase (b/f.q+(k.val:ℝ)*(2*Real.pi*frequency f)) := by
  rw [energy_phase_add, energy_phase_nat_mul]
  rfl

/-- Section 2 setup: the finite unitary magnetic translation cycles the
north Fourier labels, preserving the east wrap. Its conjugacies give the
identical block characteristic polynomials before Chambers is used. -/
theorem scalarHarper_north_charpoly (f : Flux) (a b : ℝ) (k : Fin f.q) :
    (scalarHarper f a (northEigenvalue f b k)).charpoly =
      (Hblock f a (b/f.q)).charpoly := by
  rw [northEigenvalue_phase, scalarHarper_phase]
  exact BlockSteps.northBlock_charpoly_nat f a (b/f.q) k.val

/-- A block diagonal characteristic polynomial is the product of its block polynomials. -/
theorem energy_charpoly_blockDiagonal {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.blockDiagonal B).charpoly = ∏ i, (B i).charpoly := by
  apply Polynomial.funext
  intro E
  simp only [Polynomial.eval_prod, eval_charpoly, scalar_apply]
  rw [← Matrix.det_blockDiagonal]
  congr 1
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases hkl : k=l
  · subst l
    simp [Matrix.sub_apply, diagonal_apply, blockDiagonal_apply]
  · have hp : (i,k) ≠ (j,l) := by intro h; exact hkl (congrArg Prod.snd h)
    simp [Matrix.sub_apply, diagonal_apply, blockDiagonal_apply, hkl, hp]

theorem energy_charpoly_intertwine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H T S R : Matrix ι ι ℂ) (hSR : S*R=1) (hRS : R*S=1) (h : H*S=S*T) :
    H.charpoly=T.charpoly := by
  have heq : R*H*S=T := by rw [mul_assoc,h,← mul_assoc,hRS,one_mul]
  rw [← heq, Matrix.charpoly_mul_comm, ← mul_assoc,hSR,one_mul]

/-- The full magnetic square written as a tensor product of its east and north cells. -/
def finiteSquare (f : Flux) (a b : ℝ) :
    Matrix (Fin f.q × Fin f.q) (Fin f.q × Fin f.q) ℂ :=
  (blockU f a ⊗ₖ (1 : Block f)) + (northClock f ⊗ₖ blockU f b) +
    (blockU f a ⊗ₖ (1 : Block f)).conjTranspose +
      (northClock f ⊗ₖ blockU f b).conjTranspose

def finiteSquareDiagonal (f : Flux) (a b : ℝ) :
    Matrix (Fin f.q × Fin f.q) (Fin f.q × Fin f.q) ℂ :=
  (blockU f a ⊗ₖ (1 : Block f)) +
    (northClock f ⊗ₖ Matrix.diagonal (northEigenvalue f b)) +
      ((blockU f a).conjTranspose ⊗ₖ (1 : Block f)) +
        ((northClock f).conjTranspose ⊗ₖ Matrix.diagonal (fun k => (northEigenvalue f b k)⁻¹))

theorem finiteSquare_fourier (f : Flux) (hq : 2 ≤ f.q) (a b : ℝ) :
    finiteSquare f a b * ((1 : Block f) ⊗ₖ northFourierMatrix f b) =
      ((1 : Block f) ⊗ₖ northFourierMatrix f b) * finiteSquareDiagonal f a b := by
  simp only [finiteSquare, finiteSquareDiagonal, conjTranspose_kronecker,
    conjTranspose_one, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one,
    northFourier_forward f hq, northFourier_backward f hq]

theorem finiteSquareDiagonal_blocks (f : Flux) (a b : ℝ) :
    finiteSquareDiagonal f a b =
      Matrix.blockDiagonal (fun k => scalarHarper f a (northEigenvalue f b k)) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases hkl : k=l
  · subst l
    simp [finiteSquareDiagonal, scalarHarper, Matrix.kronecker_apply,
      blockDiagonal_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  · simp [finiteSquareDiagonal, scalarHarper, Matrix.kronecker_apply,
      blockDiagonal_apply, Matrix.add_apply, Matrix.smul_apply, diagonal_apply, hkl]

/-- Section 2 setup: Fourier splitting followed by the unitary magnetic
translation cycle gives the q-fold repeated north-block determinant. -/
theorem energy_full_determinant (f : Flux) (a b : ℝ) :
    (finiteSquare f a b).charpoly=((Hblock f a (b/f.q)).charpoly)^f.q := by
  by_cases hq : f.q=1
  · cases f with
    | mk p q hpos hred hlt =>
      simp only at hq
      subst q
      let : Unique (Fin 1 × Fin 1) :=
        { default := (0,0), uniq := fun x =>
            Prod.ext (Subsingleton.elim x.1 0) (Subsingleton.elim x.2 0) }
      simp [finiteSquare, northClock, Hblock, blockU, blockV, Matrix.charpoly,
        Matrix.charmatrix, Matrix.det_unique, Matrix.kroneckerMap_apply, frequency,
        Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply, conjTranspose_apply]
  · have hq2 : 2 ≤ f.q := by have := f.q_pos; omega
    let S := (1 : Block f) ⊗ₖ northFourierMatrix f b
    let R := (1 : Block f) ⊗ₖ (northFourierMatrix f b)⁻¹
    have hunit := isUnit_iff_ne_zero.mpr (northFourierMatrix_det_ne_zero f b)
    have hSR : S*R=1 := by
      dsimp only [S,R]
      rw [← mul_kronecker_mul, one_mul, Matrix.mul_nonsing_inv _ hunit, one_kronecker_one]
    have hRS : R*S=1 := by
      dsimp only [S,R]
      rw [← mul_kronecker_mul, one_mul, Matrix.nonsing_inv_mul _ hunit, one_kronecker_one]
    rw [energy_charpoly_intertwine _ _ S R hSR hRS (finiteSquare_fourier f hq2 a b),
      finiteSquareDiagonal_blocks, energy_charpoly_blockDiagonal]
    -- The printed magnetic translation identifies all q Fourier blocks.
    simp_rw [scalarHarper_north_charpoly]
    simp

end HarperSquare
