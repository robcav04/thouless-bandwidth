import HarperSquare.EnergyBloch
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open scoped ComplexConjugate Matrix.Norms.Elementwise
open Matrix
namespace HarperSquare.StopProofs

lemma swap_hermitian (f : Flux) (A : Block f) : (swap f A).conjTranspose = swap f A := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> simp [swap, conjTranspose_apply]

lemma swap_one_square (f : Flux) : swap f 1 * swap f 1 = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;>
    simp [swap, mul_apply, Fintype.sum_prod_type, Matrix.one_apply, apply_ite (starRingEnd ℂ)]
  all_goals by_cases hab : a=b <;> simp_all [eq_comm]

lemma swap_square (f : Flux) (A : Block f)
    (hA : A*A.conjTranspose = 1) (hA' : A.conjTranspose*A = 1) :
    swap f A * swap f A = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j
  · simpa [swap, mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using congrFun (congrFun hA a) b
  · simp [swap, mul_apply, Fintype.sum_prod_type]
  · simp [swap, mul_apply, Fintype.sum_prod_type]
  · simpa [swap, mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using congrFun (congrFun hA' a) b

lemma phase_unit (a : ℝ) : star (phase a)*phase a = 1 := by
  rw [Complex.star_def, phase_conj]
  exact inv_mul_cancel₀ (Complex.exp_ne_zero _)

lemma phase_conj_unit (a : ℝ) : (starRingEnd ℂ) (phase a)*phase a=1 := phase_unit a

lemma phase_unit_right (a : ℝ) : phase a*(starRingEnd ℂ) (phase a)=1 := by
  rw [mul_comm]
  exact phase_conj_unit a

lemma blockV_unitary (f : Flux) (b : ℝ) :
    (blockV f b).conjTranspose * blockV f b = 1 := by
  simp only [blockV, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  simp only [diagonal_apply, Matrix.one_apply, apply_ite (starRingEnd ℂ)]
  split_ifs <;> simp [phase_conj_unit]

lemma successor_injective (f : Flux) :
    Function.Injective (fun j : Fin f.q => (⟨(j.val+1)%f.q, Nat.mod_lt _ f.q_pos⟩ : Fin f.q)) := by
  intro i j hij
  have h := congrArg Fin.val hij
  dsimp at h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi' : i.val+1 = f.q <;> by_cases hj' : j.val+1 = f.q
  · omega
  · rw [hi', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [hj', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

lemma blockU_unitary (f : Flux) (a : ℝ) :
    (blockU f a).conjTranspose * blockU f a = 1 := by
  have hr : blockU f a * (blockU f a).conjTranspose = 1 := by
    let σ : Fin f.q → Fin f.q := fun j => ⟨(j.val+1)%f.q, Nat.mod_lt _ f.q_pos⟩
    have he (i j : Fin f.q) : blockU f a i j =
        if j = σ i then (if i.val+1=f.q then phase a else 1) else 0 := by
      simp [blockU, σ, Fin.ext_iff]
    ext i j
    simp only [mul_apply, conjTranspose_apply, he, apply_ite (starRingEnd ℂ),
      apply_ite star, star_zero, mul_ite,
      ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hinj : Function.Injective σ := successor_injective f
    simp only [hinj.eq_iff, Matrix.one_apply]
    by_cases hij : i=j
    · subst j
      simp only [ite_true]
      split_ifs <;> simp [phase_unit_right]
    · simp [hij, Ne.symm hij]
  exact (mul_eq_one_comm).mp hr

lemma pulse_unitary (f : Flux) (A : Block f) (k : ℝ)
    (hA : A.conjTranspose*A = 1) : (pulse f A k).conjTranspose * pulse f A k = 1 := by
  have hs := swap_square f A ((mul_eq_one_comm).mp hA) hA
  have ht : ((Real.cos (k/2):ℂ)^2+(Real.sin (k/2):ℂ)^2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (k/2)
  simp only [pulse, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    swap_hermitian, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hs]
  linear_combination (norm := module)
    (ht - (Real.sin (k/2):ℂ)^2*Complex.I_sq) •
      (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)

lemma tick_unitary (f : Flux) (a b k : ℝ) :
    (tick f a b k).conjTranspose * tick f a b k = 1 := by
  have hu := pulse_unitary f (blockU f a) k (blockU_unitary f a)
  have hv := pulse_unitary f (blockV f b) k (blockV_unitary f b)
  have hs : ((-Complex.I) • swap f 1).conjTranspose * ((-Complex.I) • swap f 1) = 1 := by
    simp [conjTranspose_smul, swap_hermitian, smul_mul_assoc, mul_smul_comm,
      smul_smul, swap_one_square, Complex.star_def]
  unfold tick
  rw [conjTranspose_mul, conjTranspose_mul]
  calc
    _ = ((-Complex.I) • swap f 1).conjTranspose *
        ((pulse f (blockV f b) k).conjTranspose *
        ((pulse f (blockU f a) k).conjTranspose * pulse f (blockU f a) k) *
        pulse f (blockV f b) k) * ((-Complex.I) • swap f 1) := by simp [mul_assoc]
    _ = 1 := by rw [hu, mul_one, hv, mul_one, hs]

lemma pulse_zero (f : Flux) (A : Block f) : pulse f A 0 = 1 := by simp [pulse]

lemma pulse_derivative (f : Flux) (A : Block f) :
    HasDerivAt (pulse f A) ((Complex.I/2) • swap f A) 0 := by
  have hc := ((Real.hasDerivAt_cos (0/2)).comp 0 ((hasDerivAt_id (0:ℝ)).div_const 2)).ofReal_comp
  have hs := ((Real.hasDerivAt_sin (0/2)).comp 0 ((hasDerivAt_id (0:ℝ)).div_const 2)).ofReal_comp
  have h := (hc.smul_const (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)).add
    ((hs.mul_const Complex.I).smul_const (swap f A))
  change HasDerivAt (pulse f A) _ 0 at h
  convert h using 1
  norm_num
  congr 1
  ring

lemma matrix_deriv_mul {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    {A : ℝ → Matrix m n ℂ} {B : ℝ → Matrix n l ℂ}
    {A' : Matrix m n ℂ} {B' : Matrix n l ℂ} {x : ℝ}
    (ha : HasDerivAt A A' x) (hb : HasDerivAt B B' x) :
    HasDerivAt (fun k => A k*B k) (A'*B x+A x*B') x := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp ha i) a).mul
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hb a) j)))
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using h

lemma tick_derivative (f : Flux) (a b : ℝ) :
    HasDerivAt (tick f a b)
      ((1/2 : ℂ) • ((swap f (blockU f a)+swap f (blockV f b))*swap f 1)) 0 := by
  have h := matrix_deriv_mul
    (matrix_deriv_mul (pulse_derivative f (blockU f a))
      (pulse_derivative f (blockV f b)))
    (hasDerivAt_const (0:ℝ) ((-Complex.I) • swap f 1))
  convert h using 1
  · rfl
  · simp only [pulse_zero, mul_one, one_mul, mul_zero, add_zero,
      add_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hi : (Complex.I/2)*(-Complex.I)=(1/2:ℂ) := by
      linear_combination -(1/2:ℂ)*Complex.I_sq
    simp only [smul_add, smul_smul]
    have hi' : -Complex.I*(Complex.I/2)=(1/2:ℂ) := by rw [mul_comm]; exact hi
    rw [hi']

end HarperSquare.StopProofs
