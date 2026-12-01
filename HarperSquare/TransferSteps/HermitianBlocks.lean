import HarperSquare.ProveSite.CutBlocks

/-! Proposition 4.1, Step 2: the block Hermitian part, the change of
first-channel basis, and cancellation of the mixed blocks on squaring. -/
noncomputable section
open Matrix
namespace HarperSquare.TransferSteps
open ProveSite

theorem channels_add {q : ℕ} (A B C D E F G H : Matrix (Fin q) (Fin q) ℂ) :
    channels A B C D+channels E F G H=channels (A+E) (B+F) (C+G) (D+H) := by
  ext ⟨i,a⟩ ⟨j,b⟩; cases i <;> cases j <;> rfl

theorem channels_star {q : ℕ} (A B C D : Matrix (Fin q) (Fin q) ℂ) :
    (channels A B C D).conjTranspose=
      channels A.conjTranspose C.conjTranspose B.conjTranspose D.conjTranspose := by
  ext ⟨i,a⟩ ⟨j,b⟩; cases i <;> cases j <;> rfl

theorem channels_one (q : ℕ) :
    channels (1 : Matrix (Fin q) (Fin q) ℂ) 0 0 1=1 := by
  ext ⟨i,a⟩ ⟨j,b⟩; cases i <;> cases j <;> simp [channels,Matrix.one_apply]

theorem channels_smul {q : ℕ} (c : ℂ) (A B C D : Matrix (Fin q) (Fin q) ℂ) :
    c • channels A B C D=channels (c • A) (c • B) (c • C) (c • D) := by
  ext ⟨i,a⟩ ⟨j,b⟩; cases i <;> cases j <;> rfl

/-- The skew on-site terms cancel, and UV*=-V*U doubles the
off-diagonal Hermitian blocks, just as displayed in Step 2. -/
theorem tick_hermitian_blocks (f : Flux) (a b k : ℝ)
    (hanti : (blockV f b).conjTranspose*blockU f a =
      -(blockU f a*(blockV f b).conjTranspose)) :
    tick f a b k+(tick f a b k).conjTranspose =
      channels
        (((Real.cos (k/2):ℂ)*(Real.sin (k/2):ℂ)) • Hblock f a b)
        ((2*Complex.I*(Real.sin (k/2):ℂ)^2) • (blockU f a*(blockV f b).conjTranspose))
        ((-2*Complex.I*(Real.sin (k/2):ℂ)^2) • (blockV f b*(blockU f a).conjTranspose))
        (((Real.cos (k/2):ℂ)*(Real.sin (k/2):ℂ)) • Hblock f a b) := by
  have hanti' := congrArg Matrix.conjTranspose hanti
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_neg] at hanti'
  rw [tick,pulse_pair_blocks,channels_star,channels_add]
  congr 1 <;>
    simp only [conjTranspose_smul,conjTranspose_sub,conjTranspose_add,conjTranspose_mul,conjTranspose_neg,
      conjTranspose_conjTranspose,conjTranspose_one,Complex.star_def,map_mul,map_pow,map_neg,
      Complex.conj_ofReal,Complex.conj_I,hanti,hanti',Hblock,smul_add,smul_sub,
      smul_neg,smul_smul]
  all_goals module

/-- Conjugating the first channel by T=UV* reverses H and changes
the off-diagonal blocks to scalar multiples of the identity. -/
theorem hermitian_channel_gauge {q : ℕ} (H T : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℂ) (hT : T.conjTranspose*T=1) (hH : T.conjTranspose*H*T = -H) :
    (channels T 0 0 1).conjTranspose *
      channels (a • H) ((Complex.I*b) • T) ((-Complex.I*b) • T.conjTranspose) (a • H) *
      channels T 0 0 1 =
    channels ((-a) • H) ((Complex.I*b) • 1) ((-Complex.I*b) • 1) (a • H) := by
  rw [channels_star,channels_mul,channels_mul]
  simp only [conjTranspose_zero,conjTranspose_one,mul_zero,zero_mul,add_zero,zero_add,
    one_mul,mul_one,Matrix.mul_smul,Matrix.smul_mul,hT,hH,smul_neg,neg_smul]

/-- Squaring cancels the mixed channel blocks. Chambers' H² value
is supplied by the caller, as in the next sentence of the preprint. -/
theorem hermitian_channel_square {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ)
    (a b e : ℂ) (hH : H*H=e • 1) :
    channels ((-a) • H) ((Complex.I*b) • 1) ((-Complex.I*b) • 1) (a • H) *
      channels ((-a) • H) ((Complex.I*b) • 1) ((-Complex.I*b) • 1) (a • H) =
      (a^2*e+b^2) • (1 : Matrix (Bool × Fin q) (Bool × Fin q) ℂ) := by
  rw [channels_mul,← channels_one,channels_smul]
  congr 1 <;>
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,one_mul,mul_one,hH,
      smul_zero]
  all_goals
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul]
    ring_nf <;> simp [Complex.I_sq]

end HarperSquare.TransferSteps
