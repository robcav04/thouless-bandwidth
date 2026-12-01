import HarperSquare.WalkSteps.Polarisation
import HarperSquare.StopProofs.Reciprocity

/-! §3.1: the stopped matrices, by the printed block algebra. -/
noncomputable section
open Matrix
namespace HarperSquare.WalkSteps

def channelDiagonal (f : Flux) (A B : Block f) : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ :=
  fun i j => if i.1=j.1 then (if i.1 then B i.2 j.2 else A i.2 j.2) else 0

def channelOffDiagonal (f : Flux) (A B : Block f) : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ :=
  fun i j => if i.1=j.1 then 0 else (if i.1 then B i.2 j.2 else A i.2 j.2)

lemma swap_pair (f : Flux) (A B : Block f) :
    swap f A*swap f B=channelDiagonal f (A*B.conjTranspose) (A.conjTranspose*B) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> simp [swap,channelDiagonal,mul_apply,Fintype.sum_prod_type]

lemma diagonal_swap (f : Flux) (A B : Block f) :
    channelDiagonal f A B*swap f 1=channelOffDiagonal f A B := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;>
    simp [swap,channelDiagonal,channelOffDiagonal,mul_apply,Fintype.sum_prod_type,
      Matrix.one_apply,conjTranspose_apply]

lemma off_diagonal_square (f : Flux) (A B : Block f) :
    channelOffDiagonal f A B*channelOffDiagonal f A B=channelDiagonal f (A*B) (B*A) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;>
    simp [channelDiagonal,channelOffDiagonal,mul_apply,Fintype.sum_prod_type]

lemma channel_diagonal_scalar (f : Flux) (c : ℂ) :
    channelDiagonal f (c • 1) (c • 1)=c • 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;> simp [channelDiagonal,Matrix.one_apply]

lemma block_magnetic_commutation (f : Flux) (a b : ℝ) :
    blockU f a*blockV f b=omega f • (blockV f b*blockU f a) := by
  have hv (j : Fin f.q) : phase (2*Real.pi*frequency f*j.val+b)=omega f^j.val*phase b := by
    rw [StopProofs.phase_add]
    congr 1
    rw [omega, ← StopProofs.phase_nat_mul]
    congr 1
    ring
  ext i j
  simp only [blockV, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, hv]
  unfold blockU
  split_ifs with hj hi
  all_goals try simp
  all_goals
    have he : omega f^j.val=omega f*omega f^i.val := by
      rw [hj]
      by_cases hlast : i.val+1=f.q
      · rw [hlast,Nat.mod_self,pow_zero,← pow_succ',hlast,(omega_primitive f).pow_eq_one]
      · rw [Nat.mod_eq_of_lt (by omega),pow_succ']
    rw [he]
    ring

lemma magnetic_commutators (f : Flux) (a b : ℝ) :
    blockU f a*(blockV f b).conjTranspose*(blockU f a).conjTranspose*blockV f b =
      (omega f)⁻¹ • (1 : Block f) ∧
    (blockU f a).conjTranspose*blockV f b*blockU f a*(blockV f b).conjTranspose =
      (omega f)⁻¹ • (1 : Block f) := by
  let U := blockU f a
  let V := blockV f b
  have hu : U.conjTranspose*U=1 := StopProofs.blockU_unitary f a
  have huv : U*U.conjTranspose=1 := mul_eq_one_comm.mp hu
  have hv : V.conjTranspose*V=1 := StopProofs.blockV_unitary f b
  have hvv : V*V.conjTranspose=1 := mul_eq_one_comm.mp hv
  have hcomm : U*V=omega f • (V*U) := block_magnetic_commutation f a b
  have hw := omega_ne_zero f
  have hreverse : V*U=(omega f)⁻¹ • (U*V) := by rw [hcomm,smul_smul,inv_mul_cancel₀ hw,one_smul]
  have hm := congrArg (fun M : Block f => V.conjTranspose*M*U.conjTranspose) hcomm
  have htwist : V.conjTranspose*U=omega f • (U*V.conjTranspose) := by
    calc
      _ = V.conjTranspose*(U*V)*V.conjTranspose := by simp only [mul_assoc,hvv,mul_one]
      _ = _ := by
        rw [hcomm]
        simp only [Matrix.smul_mul,Matrix.mul_smul,← mul_assoc,hv,one_mul]
  have htwist' : U*V.conjTranspose=(omega f)⁻¹ • (V.conjTranspose*U) := by
    rw [htwist,smul_smul,inv_mul_cancel₀ hw,one_smul]
  constructor
  · change U*V.conjTranspose*U.conjTranspose*V=_
    rw [htwist']
    simp only [Matrix.smul_mul,mul_assoc,huv,mul_one,hv]
  · change U.conjTranspose*V*U*V.conjTranspose=_
    rw [mul_assoc U.conjTranspose V U,hreverse]
    simp only [Matrix.mul_smul,Matrix.smul_mul,← mul_assoc,hu,one_mul,hvv]

lemma tick_zero_square (f : Flux) (a b : ℝ) : tick f a b 0*tick f a b 0= -1 := by
  simp only [tick,StopProofs.pulse_zero,one_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,StopProofs.swap_one_square]
  norm_num

lemma tick_pi_square (f : Flux) (a b : ℝ) :
    tick f a b Real.pi*tick f a b Real.pi=(-(omega f)⁻¹) • 1 := by
  have hp (A : Block f) : pulse f A Real.pi=Complex.I • swap f A := by simp [pulse]
  have ht : tick f a b Real.pi=Complex.I •
      channelOffDiagonal f (blockU f a*(blockV f b).conjTranspose)
        ((blockU f a).conjTranspose*blockV f b) := by
    rw [tick,hp,hp]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,swap_pair,diagonal_swap]
    norm_num
  rw [ht,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,off_diagonal_square]
  obtain ⟨h1,h2⟩ := magnetic_commutators f a b
  simp only [← mul_assoc]
  rw [h1,h2,channel_diagonal_scalar,smul_smul]
  congr 1
  ring

def channelSign (f : Flux) : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ :=
  diagonal (fun i => if i.1 then -1 else 1)

lemma stopped_chiral (f : Flux) (a b k : ℝ) (hk : k=0 ∨ k=Real.pi) :
    channelSign f*tick f a b k*channelSign f= -tick f a b k := by
  have hoff : ∀ i j, i.1=j.1 → tick f a b k i j=0 := by
    intro i j hij
    rcases hk with rfl | rfl
    · simp [tick,StopProofs.pulse_zero,swap,hij]
    · have hp (A : Block f) : pulse f A Real.pi=Complex.I • swap f A := by simp [pulse]
      simp only [tick,hp,Matrix.smul_mul,Matrix.mul_smul,smul_smul,swap_pair,diagonal_swap]
      simp [channelOffDiagonal,hij]
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [channelSign,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.neg_apply]
  cases i <;> cases j <;> simp [hoff]

end HarperSquare.WalkSteps
