import HarperSquare.ProveEdges.TiedBlock
import HarperSquare.ProveEdges.Weyl

noncomputable section
open scoped ComplexConjugate
open Matrix Polynomial
namespace HarperSquare.ProveEdges

def firstForward (f : Flux) (γ : ℝ) : Block f := fun i j =>
  if j.val = (i.val+1)%f.q then
    (1+omega f^i.val*tiedY f)*(if i.val = 0 then phase γ else 1)
  else 0

def firstBlock (f : Flux) (γ : ℝ) : Block f :=
  firstForward f γ+(firstForward f γ).conjTranspose

def firstGauge (f : Flux) (γ : ℝ) : Block f :=
  Matrix.diagonal (fun i : Fin f.q => if i.val = 0 then 1 else phase γ)

lemma phase_star_mul (γ : ℝ) : star (phase γ)*phase γ = 1 := by
  simp [Complex.star_def, Complex.conj_mul', phase, Complex.norm_exp]

lemma firstGauge_unitary (f : Flux) (γ : ℝ) :
    firstGauge f γ*(firstGauge f γ).conjTranspose = 1 := by
  have hunit (i : Fin f.q) :
      (if i.val = 0 then (1:ℂ) else phase γ)*star (if i.val = 0 then (1:ℂ) else phase γ) = 1 := by
    split_ifs
    · simp
    · rw [mul_comm, phase_star_mul]
  simp only [firstGauge, diagonal_conjTranspose, diagonal_mul_diagonal]
  simpa only [Pi.star_apply, hunit] using (Matrix.diagonal_one (n := Fin f.q) (α := ℂ))

/-- Proposition 9.5: move the whole variable wrap from the closing bond
to the bond at index zero by a diagonal unitary site rephasing. -/
lemma firstGauge_forward (f : Flux) (hq : 1 < f.q) (γ : ℝ) :
    (firstGauge f γ).conjTranspose*tiedForward f γ*firstGauge f γ = firstForward f γ := by
  have hc : (starRingEnd ℂ) (phase γ)*phase γ = 1 := phase_star_mul γ
  ext i j
  simp only [firstGauge, diagonal_conjTranspose, diagonal_mul, mul_diagonal, Pi.star_apply]
  by_cases he : j.val = (i.val+1)%f.q
  · have hj : j = nextSite f i := Fin.ext he
    subst j
    by_cases hi : i.val = 0
    · have hl : i.val+1 < f.q := by omega
      have hn : (nextSite f i).val = 1 := by simp [nextSite, hi, Nat.mod_eq_of_lt hq]
      simp [tiedForward, firstForward, hi, hl, hn, nextSite, hq, show f.q ≠ 1 by omega]
    · by_cases hl : i.val+1 < f.q
      · have hn : (nextSite f i).val ≠ 0 := by
          simp only [nextSite, Nat.mod_eq_of_lt hl]
          omega
        simp [tiedForward, firstForward, nextSite, hi, hl, Nat.mod_eq_of_lt hl]
        linear_combination (1+omega f^i.val*tiedY f)*hc
      · have heq : i.val+1 = f.q := by have := i.isLt; omega
        have hn : (nextSite f i).val = 0 := by simp [nextSite, heq]
        simp [tiedForward, firstForward, nextSite, hi, hl, heq]
        linear_combination (1+omega f^i.val*tiedY f)*hc
  · simp [tiedForward, firstForward, he]

lemma firstGauge_block (f : Flux) (hq : 1 < f.q) (γ : ℝ) :
    (firstGauge f γ).conjTranspose*tiedBlock f γ*firstGauge f γ = firstBlock f γ := by
  rw [tiedBlock, firstBlock, mul_add, add_mul, firstGauge_forward f hq γ]
  congr 1
  rw [← firstGauge_forward f hq γ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [mul_assoc]

lemma firstBlock_charpoly (f : Flux) (hq : 1 < f.q) (γ : ℝ) :
    (firstBlock f γ).charpoly = (tiedBlock f γ).charpoly := by
  rw [← firstGauge_block f hq γ, Matrix.charpoly_mul_comm, ← mul_assoc,
    firstGauge_unitary, one_mul]

lemma firstBlock_hermitian (f : Flux) (γ : ℝ) : (firstBlock f γ).IsHermitian :=
  Matrix.isHermitian_add_transpose_self _

lemma first_bond_norm (f : Flux) :
    ‖1+tiedY f‖ = 2*Real.sin (Real.pi/(2*f.q)) := by
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  have hq1 : (1:ℝ) ≤ f.q := by exact_mod_cast f.q_pos
  have ha : 0 < Real.pi/(2*f.q) := div_pos Real.pi_pos (by positivity)
  have haπ : Real.pi/(2*f.q) < Real.pi := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2*f.q)).mpr
    nlinarith [Real.pi_pos]
  have hs := (Real.sin_pos_of_pos_of_lt_pi ha haπ).le
  have he : phase (Real.pi/f.q) =
      Complex.exp (((2*(Real.pi/(2*f.q)):ℝ):ℂ)*Complex.I) := by
    unfold phase
    congr 2
    push_cast
    field_simp
    <;> ring
  rw [tiedY, ← sub_eq_add_neg, he,
    AMOBackground.ChordLength.norm_one_sub_exp_double, abs_of_nonneg hs]

end HarperSquare.ProveEdges
