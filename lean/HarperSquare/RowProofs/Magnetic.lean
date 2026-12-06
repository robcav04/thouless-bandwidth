import HarperSquare.EnergyFourier
import HarperSquare.RowProofs.Spectral
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section
open Matrix Polynomial
namespace HarperSquare.RowProofs

theorem cancel_right_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F A B : Matrix ι ι ℂ) (hF : F.det ≠ 0) (h : A*F = B*F) : A = B :=
  Matrix.mul_left_injective_of_inv F F⁻¹
    (Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr hF)) h

theorem intertwine_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A F B : Matrix ι ι ℂ) (h : A*F=F*B) (n : ℕ) : A^n*F=F*B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,← mul_assoc,h,mul_assoc,← pow_succ']

theorem one_site_u (f : Flux) (a : ℝ) (hq : f.q=1) : blockU f a = phase a • 1 := by
  ext i j
  have hi : i.val=0 := by have := i.isLt; omega
  have hj : j.val=0 := by have := j.isLt; omega
  have he : i=j := Fin.ext (hi.trans hj.symm)
  simp [blockU,hq,hi,hj,he]

theorem physical_u_unitary (f : Flux) (a : ℝ) :
    (blockU f a).conjTranspose*blockU f a = 1 := by
  by_cases hq : 2 ≤ f.q
  · apply cancel_right_matrix (northFourierMatrix f a) _ _ (northFourierMatrix_det_ne_zero f a)
    rw [Matrix.one_mul,mul_assoc,northFourier_forward f hq,← mul_assoc,
      northFourier_backward f hq,mul_assoc,Matrix.diagonal_mul_diagonal]
    have he : Matrix.diagonal (fun i => (northEigenvalue f a i)⁻¹*northEigenvalue f a i) =
        (1 : Block f) := by
      ext i j
      by_cases hij : i=j <;> simp [hij,Matrix.one_apply,northEigenvalue_ne_zero]
    rw [he,Matrix.mul_one]
  · have hq1 : f.q=1 := by have := f.q_pos; omega
    rw [one_site_u f a hq1]
    have hphase : (starRingEnd ℂ) (phase a) = (phase a)⁻¹ :=
      star_eq_inv_of_norm_one _ (by simp [phase,Complex.norm_exp])
    have hne : phase a ≠ 0 := Complex.exp_ne_zero _
    simp [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      hphase,hne]

theorem physical_u_period (f : Flux) (a : ℝ) : (blockU f a)^f.q = phase a • 1 := by
  by_cases hq : 2 ≤ f.q
  · apply cancel_right_matrix (northFourierMatrix f a) _ _ (northFourierMatrix_det_ne_zero f a)
    rw [intertwine_pow _ _ _ (northFourier_forward f hq a),Matrix.diagonal_pow]
    change northFourierMatrix f a * Matrix.diagonal (fun i => northEigenvalue f a i ^ f.q) = _
    have he : Matrix.diagonal (fun i => northEigenvalue f a i ^ f.q) = phase a • (1:Block f) := by
      ext i j
      by_cases hij : i=j <;> simp [hij,northEigenvalue_pow]
    rw [he]
    simp [Matrix.mul_smul,Matrix.smul_mul]
  · have hq1 : f.q=1 := by have := f.q_pos; omega
    calc
      _ = (blockU f a)^1 := congrArg (fun n : ℕ => (blockU f a)^n) hq1
      _ = _ := by rw [pow_one,one_site_u f a hq1]

theorem physical_v_unitary (f : Flux) (b : ℝ) :
    (blockV f b).conjTranspose*blockV f b = 1 := by
  rw [blockV,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i=j
  · subst j
    have hphase (x : ℝ) : (starRingEnd ℂ) (phase x) = (phase x)⁻¹ :=
      star_eq_inv_of_norm_one _ (by simp [phase,Complex.norm_exp])
    have hne (x : ℝ) : phase x ≠ 0 := Complex.exp_ne_zero _
    simp [hphase,hne,Matrix.one_apply]
  · simp [hij]

theorem physical_v_period (f : Flux) (b : ℝ) : (blockV f b)^f.q = phase ((f.q:ℝ)*b) • 1 := by
  rw [blockV_clock,_root_.smul_pow]
  have hclock : (northClock f)^f.q = 1 := by
    rw [northClock,Matrix.diagonal_pow]
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Pi.pow_apply,Matrix.one_apply_eq]
      rw [← pow_mul,mul_comm i.val f.q,pow_mul,(omega_primitive f).pow_eq_one,one_pow]
    · simp [hij,Matrix.one_apply]
  rw [hclock,energy_phase_nat_mul]

theorem physical_weyl (f : Flux) (a b : ℝ) :
    blockU f a*blockV f b = omega f • (blockV f b*blockU f a) := by
  rw [blockV_clock]
  ext i j
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
    northClock,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hj : j.val=(i.val+1)%f.q
  · have hp : omega f^j.val = omega f*omega f^i.val := by
      by_cases hi : i.val+1=f.q
      · have hj0 : j.val=0 := by rw [hi,Nat.mod_self] at hj; exact hj
        rw [hj0,pow_zero,← pow_succ',hi,(omega_primitive f).pow_eq_one]
      · have hlt : i.val+1<f.q := by have := i.isLt; omega
        rw [Nat.mod_eq_of_lt hlt] at hj
        rw [hj,pow_succ]
        ring
    simp only [blockU,hj,ite_true]
    rw [← hj,hp]
    ring
  · simp [blockU,hj]

theorem skew_commute_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (c : ℂ) (h : B*A=c • (A*B)) (n : ℕ) :
    B^n*A = c^n • (A*B^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,Matrix.mul_smul,← mul_assoc,h,
      Matrix.smul_mul,smul_smul,pow_succ',mul_assoc,← pow_succ']
    rw [mul_comm (c^n) c]

theorem skew_product_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (c : ℂ) (h : B*A=c • (A*B)) (n : ℕ) :
    (A*B)^n = c^(∑ j ∈ Finset.range n,j) • (A^n*B^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Matrix.smul_mul,mul_assoc,← mul_assoc (B^n),
      skew_commute_power A B c h,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      ← pow_add,Finset.sum_range_succ]
    congr 1
    simp only [← mul_assoc,pow_succ]

theorem omega_power_sum (f : Flux) :
    omega f^(∑ j ∈ Finset.range f.q,j) = (-1:ℂ)^(f.q+1) := by
  have hp := X_pow_sub_C_eq_prod (omega_primitive f) f.q_pos (one_pow f.q : (1:ℂ)^f.q=1)
  have he := congrArg (Polynomial.eval (0:ℂ)) hp
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_prod,zero_pow (ne_of_gt f.q_pos),zero_sub,mul_one] at he
  rw [Finset.prod_neg,Finset.card_range,Finset.prod_pow_eq_pow_sum] at he
  have hs : (-1:ℂ)^f.q*(-1)^f.q=1 := by
    rw [← pow_add,← two_mul,pow_mul]
    norm_num
  calc
    _ = (-1:ℂ)^f.q*((-1)^f.q*omega f^(∑ j ∈ Finset.range f.q,j)) := by
      rw [← mul_assoc,hs,one_mul]
    _ = (-1:ℂ)^f.q*(-1) := by rw [← he]
    _ = _ := by rw [pow_succ]

def transverseShift (f : Flux) (a b : ℝ) : Block f :=
  blockV f b*(blockU f a).conjTranspose

theorem transverse_period (f : Flux) (a b : ℝ) :
    (transverseShift f a b)^f.q =
      ((-1:ℂ)^(f.q+1)*phase ((f.q:ℝ)*b)/phase a) • 1 := by
  let U := blockU f a
  let V := blockV f b
  have hU : U.conjTranspose*U=1 := physical_u_unitary f a
  have hU' : U*U.conjTranspose=1 := mul_eq_one_comm.mp hU
  have hcomm : U.conjTranspose*V = (omega f)⁻¹ • (V*U.conjTranspose) := by
    have hw := congrArg (fun A : Block f => U.conjTranspose*A*U.conjTranspose)
      (physical_weyl f a b)
    change U.conjTranspose*(U*V)*U.conjTranspose =
      U.conjTranspose*((omega f) • (V*U))*U.conjTranspose at hw
    simp only [← mul_assoc,hU,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul] at hw
    have hh : V*U.conjTranspose = omega f • (U.conjTranspose*V) := by
      simpa only [mul_assoc,hU',Matrix.mul_one] using hw
    rw [hh,smul_smul,inv_mul_cancel₀ (omega_ne_zero f),one_smul]
  have hphase : (starRingEnd ℂ) (phase a) = (phase a)⁻¹ :=
    star_eq_inv_of_norm_one _ (by simp [phase,Complex.norm_exp])
  have hUd : U.conjTranspose^f.q = (phase a)⁻¹ • 1 := by
    rw [← Matrix.conjTranspose_pow]
    change ((blockU f a)^f.q).conjTranspose = _
    rw [physical_u_period,Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
    exact congrArg (fun c : ℂ => c • (1:Block f)) hphase
  have hc : ((omega f)⁻¹)^(∑ j ∈ Finset.range f.q,j) = (-1:ℂ)^(f.q+1) := by
    rw [inv_pow,omega_power_sum]
    rw [← inv_pow]
    norm_num
  unfold transverseShift
  rw [skew_product_power _ _ _ hcomm, hc,physical_v_period, hUd]
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,div_eq_mul_inv,mul_assoc,mul_comm]

end HarperSquare.RowProofs
