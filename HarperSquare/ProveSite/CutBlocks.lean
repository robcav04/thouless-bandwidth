import HarperSquare.ProveSite.CutTick

/-! Proposition 5.3: expand the two pulses into their forward/backward
blocks before applying the triangular Schur complement. -/
noncomputable section
open Matrix
namespace HarperSquare.ProveSite

def channels {q : ℕ} (A B C D : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Bool × Fin q) (Bool × Fin q) ℂ := fun i j =>
  if i.1 then (if j.1 then D i.2 j.2 else C i.2 j.2)
    else (if j.1 then B i.2 j.2 else A i.2 j.2)

theorem channels_mul {q : ℕ} (A B C D A' B' C' D' : Matrix (Fin q) (Fin q) ℂ) :
    channels A B C D * channels A' B' C' D' =
      channels (A*A'+B*C') (A*B'+B*D') (C*A'+D*C') (C*B'+D*D') := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;>
    simp [channels,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,
      Matrix.add_apply,Finset.sum_add_distrib,add_comm]

theorem pulse_channels (f : Flux) (A : Block f) (k : ℝ) :
    pulse f A k = channels ((Real.cos (k/2):ℂ) • 1)
      (((Real.sin (k/2):ℂ)*Complex.I) • A)
      (((Real.sin (k/2):ℂ)*Complex.I) • A.conjTranspose)
      ((Real.cos (k/2):ℂ) • 1) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;>
    simp [pulse,swap,channels,Matrix.one_apply,Matrix.smul_apply]

theorem channels_site_tick (f : Flux) :
    (-Complex.I) • swap f 1 = channels 0 ((-Complex.I) • (1 : Block f))
      ((-Complex.I) • (1 : Block f)) 0 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> simp [swap,channels,Matrix.one_apply,eq_comm]

theorem pulse_pair_blocks (f : Flux) (A B : Block f) (k : ℝ) :
    pulse f A k * pulse f B k * (-Complex.I) • swap f 1 =
      channels
        (((Real.cos (k/2):ℂ)*(Real.sin (k/2):ℂ)) • (A+B))
        ((-Complex.I) • (((Real.cos (k/2):ℂ)^2) • (1 : Block f)-
          ((Real.sin (k/2):ℂ)^2) • (A*B.conjTranspose)))
        ((-Complex.I) • (((Real.cos (k/2):ℂ)^2) • (1 : Block f)-
          ((Real.sin (k/2):ℂ)^2) • (A.conjTranspose*B)))
        (((Real.cos (k/2):ℂ)*(Real.sin (k/2):ℂ)) • (A.conjTranspose+B.conjTranspose)) := by
  rw [pulse_channels,pulse_channels,channels_site_tick,channels_mul,channels_mul]
  congr 1 <;>
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_neg,Matrix.neg_mul,zero_add,add_zero,add_mul,smul_smul,smul_add,
      smul_sub,sub_smul,neg_smul,smul_neg]
  all_goals match_scalars
  all_goals ring_nf
  all_goals simp [Complex.I_sq,pow_succ]

end HarperSquare.ProveSite
