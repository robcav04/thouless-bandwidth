import HarperSquare.ProveWalk.AxialPulse

/-! Sampling the Landau pulse at successive east sites in
Proposition 6.1. Powers of the actual wrapped east shift encode the
site index, including the boundary multiplier after q steps. -/
set_option autoImplicit false
noncomputable section
open Matrix
namespace HarperSquare.ProveWalk

def eastSample (f : Flux) (a : ℝ) (n : ℕ) : (Fin f.q → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj ⟨0,f.q_pos⟩).comp (((blockU f a)^n).toLin')

@[simp] lemma eastSample_apply (f : Flux) (a : ℝ) (n : ℕ) (w : Fin f.q → ℂ) :
    eastSample f a n w = ((blockU f a)^n).mulVec w ⟨0,f.q_pos⟩ := rfl

lemma eastSample_shift (f : Flux) (a : ℝ) (n : ℕ) (w : Fin f.q → ℂ) :
    eastSample f a n ((blockU f a).mulVec w) = eastSample f a (n+1) w := by
  simp only [eastSample_apply,Matrix.mulVec_mulVec,pow_succ]

lemma eastSample_unshift (f : Flux) (a : ℝ) (n : ℕ) (w : Fin f.q → ℂ) :
    eastSample f a (n+1) ((blockU f a).conjTranspose.mulVec w) = eastSample f a n w := by
  have hu := mul_eq_one_comm.mp (StopProofs.blockU_unitary f a)
  simp only [eastSample_apply,Matrix.mulVec_mulVec,pow_succ,Matrix.mul_assoc,hu,Matrix.mul_one]

lemma blockV_zero_action (f : Flux) (b : ℝ) (w : Fin f.q → ℂ) :
    (blockV f b).mulVec w ⟨0,f.q_pos⟩ = phase b*w ⟨0,f.q_pos⟩ := by
  simp [blockV_clock,northClock,Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

lemma blockV_star_zero_action (f : Flux) (b : ℝ) (w : Fin f.q → ℂ) :
    (blockV f b).conjTranspose.mulVec w ⟨0,f.q_pos⟩ = (phase b)⁻¹*w ⟨0,f.q_pos⟩ := by
  have hb : star (phase b) = (phase b)⁻¹ :=
    RowProofs.star_eq_inv_of_norm_one _ (by simp [phase,Complex.norm_exp])
  change (starRingEnd ℂ) (phase b) = (phase b)⁻¹ at hb
  simp [blockV_clock,northClock,Matrix.mulVec,dotProduct,Matrix.conjTranspose_smul,
    Matrix.diagonal_conjTranspose,Matrix.diagonal_apply,hb,apply_ite (starRingEnd ℂ)]

lemma eastSample_north (f : Flux) (a b : ℝ) (n : ℕ) (w : Fin f.q → ℂ) :
    eastSample f a n ((blockV f b).mulVec w) =
      (omega f^n*phase b)*eastSample f a n w := by
  simp only [eastSample_apply,Matrix.mulVec_mulVec,blockU_power_blockV,Matrix.smul_mulVec,
    Pi.smul_apply,smul_eq_mul]
  rw [← Matrix.mulVec_mulVec,blockV_zero_action]
  ring

lemma eastSample_north_star (f : Flux) (a b : ℝ) (n : ℕ) (w : Fin f.q → ℂ) :
    eastSample f a n ((blockV f b).conjTranspose.mulVec w) =
      (omega f^n*phase b)⁻¹*eastSample f a n w := by
  simp only [eastSample_apply,Matrix.mulVec_mulVec,blockU_power_blockV_star,Matrix.smul_mulVec,
    Pi.smul_apply,smul_eq_mul]
  rw [← Matrix.mulVec_mulVec,blockV_star_zero_action]
  simp [_root_.mul_inv_rev,mul_assoc,mul_comm]

lemma eastSample_period (f : Flux) (a : ℝ) (w : Fin f.q → ℂ) :
    eastSample f a f.q w = phase a*eastSample f a 0 w := by
  simp [eastSample_apply,RowProofs.physical_u_period,Matrix.smul_mulVec]

lemma eastSample_separates (f : Flux) (a : ℝ) (w : Fin f.q → ℂ)
    (hw : ∀ n, n < f.q → eastSample f a n w = 0) : w = 0 :=
  blockU_samples_separate f a w hw

end HarperSquare.ProveWalk
