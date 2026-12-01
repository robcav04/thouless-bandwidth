import HarperSquare.StopProofs.MatrixAnalytic

noncomputable section
open scoped Matrix.Norms.Elementwise Topology
open Matrix
namespace HarperSquare.StopProofs

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def compress (P Q : Matrix m n ℂ) (M : Matrix m m ℂ) : Matrix n n ℂ := P.conjTranspose*M*Q

def schur (P Q : Matrix m n ℂ) (M : Matrix m m ℂ) : Matrix n n ℂ :=
  compress P P M-compress P Q M*(compress Q Q M)⁻¹*compress Q P M

lemma compress_add (P Q : Matrix m n ℂ) (M N : Matrix m m ℂ) :
    compress P Q (M+N)=compress P Q M+compress P Q N := by
  simp [compress, Matrix.mul_add, Matrix.add_mul]

lemma compress_sub (P Q : Matrix m n ℂ) (M N : Matrix m m ℂ) :
    compress P Q (M-N)=compress P Q M-compress P Q N := by
  simp [compress, Matrix.mul_sub, Matrix.sub_mul]

lemma compress_smul (P Q : Matrix m n ℂ) (M : Matrix m m ℂ) (c : ℂ) :
    compress P Q (c • M)=c • compress P Q M := by
  simp [compress, Matrix.mul_smul, Matrix.smul_mul]

lemma compress_one (P Q : Matrix m n ℂ) : compress P Q 1=P.conjTranspose*Q := by
  simp [compress]

lemma compress_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : Matrix m n ℂ) {M : E → Matrix m m ℂ} {x : E}
    (hM : AnalyticAt ℝ M x) : AnalyticAt ℝ (fun y => compress P Q (M y)) x :=
  matrix_mul_analytic (matrix_mul_analytic analyticAt_const hM) analyticAt_const

lemma schur_division (P Q : Matrix m n ℂ) (W T : Matrix m m ℂ) (lam k e : ℂ)
    (hk : k≠0) (hPP : P.conjTranspose*P=1) (hPQ : P.conjTranspose*Q=0)
    (hQP : Q.conjTranspose*P=0) (hW : compress P P W=lam • (1:Matrix n n ℂ))
    (hWpq : compress P Q W=0) (hWqp : compress Q P W=0) :
    (4/k) • schur P Q ((lam+k*e/4) • 1-(W+k • T)) =
      e • (1:Matrix n n ℂ)-(4:ℂ) • compress P P T-
        (4*k) • (compress P Q T*(compress Q Q ((lam+k*e/4) • 1-(W+k • T)))⁻¹*compress Q P T) := by
  have hpp : compress P P ((lam+k*e/4) • 1-(W+k • T))=
      (lam+k*e/4) • (1:Matrix n n ℂ)-lam • (1:Matrix n n ℂ)-k • compress P P T := by
    simp only [compress_sub, compress_smul, compress_add, compress_one, hPP, hW]
    module
  have hpq : compress P Q ((lam+k*e/4) • 1-(W+k • T))=-(k • compress P Q T) := by
    simp [compress_sub, compress_smul, compress_add, compress_one, hPQ, hWpq]
  have hqp : compress Q P ((lam+k*e/4) • 1-(W+k • T))=-(k • compress Q P T) := by
    simp [compress_sub, compress_smul, compress_add, compress_one, hQP, hWqp]
  unfold schur
  rw [hpp, hpq, hqp]
  have h1 : (4/k)*(lam+k*e/4)-(4/k)*lam=e := by field_simp; ring
  have h2 : (4/k)*k=4 := by field_simp
  have h3 : (4/k)*k*k=4*k := by rw [h2]
  simp only [smul_sub, smul_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.smul_mul, Matrix.mul_smul]
  linear_combination (norm := module) h1 • (1:Matrix n n ℂ) -
    h2 • compress P P T - h3 •
      (compress P Q T*(compress Q Q ((lam+k*e/4) • 1-(W+k • T)))⁻¹*compress Q P T)

set_option maxHeartbeats 1000000 in
lemma analytic_divided_schur (P Q : Matrix m n ℂ) (W : Matrix m m ℂ)
    (T : ℝ → Matrix m m ℂ) (hT : AnalyticAt ℝ T 0) (lam mu : ℂ) (hlam : lam-mu≠0)
    (hPP : P.conjTranspose*P=1) (hQQ : Q.conjTranspose*Q=1)
    (hPQ : P.conjTranspose*Q=0) (hQP : Q.conjTranspose*P=0)
    (hWpp : compress P P W=lam • (1:Matrix n n ℂ))
    (hWqq : compress Q Q W=mu • (1:Matrix n n ℂ))
    (hWpq : compress P Q W=0) (hWqp : compress Q P W=0) (e₀ : ℝ) :
    ∃ A : ℝ × ℝ → Matrix n n ℂ, AnalyticAt ℝ A (0,e₀) ∧
      A (0,e₀)=(e₀:ℂ) • (1:Matrix n n ℂ)-(4:ℂ) • compress P P (T 0) ∧
      ∀ k e : ℝ, k≠0 → A (k,e)=(4/(k:ℂ)) • schur P Q
        ((lam+(k*e/4:ℝ)) • 1-(W+(k:ℂ) • T k)) := by
  let M : ℝ × ℝ → Matrix m m ℂ := fun ke =>
    (lam+(ke.1*ke.2/4:ℝ)) • 1-(W+(ke.1:ℂ) • T ke.1)
  let G : ℝ × ℝ → Matrix n n ℂ := fun ke => compress Q Q (M ke)
  let A : ℝ × ℝ → Matrix n n ℂ := fun ke =>
    (ke.2:ℂ) • 1-(4:ℂ) • compress P P (T ke.1)-
      (4*(ke.1:ℂ)) • (compress P Q (T ke.1)*(G ke)⁻¹*compress Q P (T ke.1))
  have hTc : AnalyticAt ℝ (fun ke : ℝ × ℝ => T ke.1) (0,e₀) :=
    hT.comp_of_eq (analyticAt_fst : AnalyticAt ℝ (fun ke : ℝ × ℝ => ke.1) (0,e₀)) rfl
  have hk : AnalyticAt ℝ (fun ke : ℝ × ℝ => (ke.1:ℂ)) (0,e₀) :=
    (Complex.ofRealCLM.analyticAt _).comp analyticAt_fst
  have he : AnalyticAt ℝ (fun ke : ℝ × ℝ => (ke.2:ℂ)) (0,e₀) :=
    (Complex.ofRealCLM.analyticAt _).comp analyticAt_snd
  have hcoef : AnalyticAt ℝ (fun ke : ℝ × ℝ => lam+(ke.1*ke.2/4:ℝ)) (0,e₀) :=
    analyticAt_const.add ((Complex.ofRealCLM.analyticAt _).comp
      ((analyticAt_fst.mul analyticAt_snd).div_const))
  have hM : AnalyticAt ℝ M (0,e₀) :=
    (hcoef.smul analyticAt_const).sub (analyticAt_const.add (hk.smul hTc))
  have hG : AnalyticAt ℝ G (0,e₀) := compress_analytic Q Q hM
  have hGzero : G (0,e₀)=(lam-mu) • (1:Matrix n n ℂ) := by
    dsimp [G,M]
    simp only [zero_mul, zero_div, Complex.ofReal_zero, add_zero, zero_smul,
      compress_sub, compress_smul, compress_one, hQQ, hWqq]
    module
  have hdet : (G (0,e₀)).det≠0 := by
    rw [hGzero, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hlam
  have hGi := matrix_inv_analytic hG hdet
  have hI : AnalyticAt ℝ (fun _ : ℝ × ℝ => (1:Matrix n n ℂ)) (0,e₀) := analyticAt_const
  have h4 : AnalyticAt ℝ (fun _ : ℝ × ℝ => (4:ℂ)) (0,e₀) := analyticAt_const
  have hA : AnalyticAt ℝ A (0,e₀) := by
    convert! ((he.smul hI).sub
      (h4.smul (compress_analytic P P hTc))).sub
      ((h4.mul hk).smul
        (matrix_mul_analytic (matrix_mul_analytic (compress_analytic P Q hTc) hGi)
          (compress_analytic Q P hTc))) using 1
  refine ⟨A,hA,?_,?_⟩
  · simp [A]
  · intro k e hk0
    have hkC : (k:ℂ)≠0 := by exact_mod_cast hk0
    have h := schur_division P Q W (T k) lam (k:ℂ) (e:ℂ) hkC hPP hPQ hQP hWpp hWpq hWqp
    symm
    simpa only [A,G,M, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using h

end HarperSquare.StopProofs
