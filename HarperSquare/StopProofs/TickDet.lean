import HarperSquare.StopProofs.TickAlgebra
import HarperSquare.WalkSteps.TickExponential

noncomputable section
open Matrix
namespace HarperSquare.StopProofs

lemma bool_det (B : Matrix Bool Bool ℂ) :
    B.det = B false false * B true true - B false true * B true false := by
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv B, Matrix.det_fin_two]
  rfl

lemma pulse_det (f : Flux) (A : Block f) (k : ℝ) (hA : A.conjTranspose*A=1) :
    (pulse f A k).det = 1 := by
  -- §3.1: det(exp(ik Swap(A)/2)) = exp(ik tr(Swap(A))/2) = 1.
  exact WalkSteps.pulse_det_trace f A k hA

lemma site_tick_det (f : Flux) : (((-Complex.I) • swap f 1)).det = 1 := by
  let B : Matrix Bool Bool ℂ := fun i j => if i=j then 0 else -Complex.I
  have he : (-Complex.I) • swap f 1 = blockDiagonal (fun _ : Fin f.q => B) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    cases i <;> cases j <;> by_cases hab : a=b <;>
      simp_all [swap, Matrix.blockDiagonal, B, Matrix.one_apply, eq_comm]
  have hb : B.det=1 := by rw [bool_det]; norm_num [B]
  rw [he, det_blockDiagonal]
  simp [hb]

lemma tick_det (f : Flux) (a b k : ℝ) : (tick f a b k).det=1 := by
  rw [tick, det_mul, det_mul, pulse_det f _ k (blockU_unitary f a),
    pulse_det f _ k (blockV_unitary f b), site_tick_det, mul_one, mul_one]

end HarperSquare.StopProofs
