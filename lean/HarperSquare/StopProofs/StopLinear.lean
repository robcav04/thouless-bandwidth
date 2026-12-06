import HarperSquare.StopProofs.Schur
import HarperSquare.StopProofs.Compression
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

noncomputable section
open scoped Matrix.Norms.Elementwise Topology
open Matrix Filter
namespace HarperSquare.StopProofs

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def schurExtension (P Q : Matrix m n ℂ) (W T : Matrix m m ℂ) (lam k e : ℂ) :
    Matrix n n ℂ :=
  e • 1-(4:ℂ) • compress P P T-
    (4*k) • (compress P Q T*(compress Q Q ((lam+k*e/4) • 1-(W+k • T)))⁻¹*
      compress Q P T)

lemma schurExtension_zero (P Q : Matrix m n ℂ) (W T : Matrix m m ℂ) (lam e : ℂ) :
    schurExtension P Q W T lam 0 e=e • 1-(4:ℂ) • compress P P T := by
  simp [schurExtension]

lemma schurExtension_eq (P Q : Matrix m n ℂ) (W T : Matrix m m ℂ) (lam k e : ℂ)
    (hk : k≠0) (hPP : P.conjTranspose*P=1) (hPQ : P.conjTranspose*Q=0)
    (hQP : Q.conjTranspose*P=0) (hW : compress P P W=lam • (1:Matrix n n ℂ))
    (hWpq : compress P Q W=0) (hWqp : compress Q P W=0) :
    schurExtension P Q W T lam k e=
      (4/k) • schur P Q ((lam+k*e/4) • 1-(W+k • T)) :=
  (schur_division P Q W T lam k e hk hPP hPQ hQP hW hWpq hWqp).symm

lemma schur_scaled_extension (P Q : Matrix m n ℂ) (W T : Matrix m m ℂ) (lam k e : ℂ)
    (hPP : P.conjTranspose*P=1) (hPQ : P.conjTranspose*Q=0)
    (hQP : Q.conjTranspose*P=0) (hW : compress P P W=lam • (1:Matrix n n ℂ))
    (hWpq : compress P Q W=0) (hWqp : compress Q P W=0) :
    schur P Q ((lam+k*e/4) • 1-(W+k • T))=
      (k/4) • schurExtension P Q W T lam k e := by
  by_cases hk : k=0
  · subst k
    simp [schur, schurExtension, compress_sub, compress_smul, compress_add,
      compress_one,hPP,hPQ,hQP,hW,hWpq,hWqp]
  · rw [schurExtension_eq P Q W T lam k e hk hPP hPQ hQP hW hWpq hWqp,smul_smul,
      show k/4*(4/k)=(1:ℂ) by field_simp,one_smul]

lemma schurExtension_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : Matrix m n ℂ) (W : Matrix m m ℂ) (T : E → Matrix m m ℂ)
    (k e : E → ℂ) (lam mu : ℂ) (x : E) (hT : AnalyticAt ℝ T x)
    (hk : AnalyticAt ℝ k x) (he : AnalyticAt ℝ e x) (hk0 : k x=0)
    (hQQ : Q.conjTranspose*Q=1) (hWqq : compress Q Q W=mu • (1:Matrix n n ℂ))
    (hgap : lam-mu≠0) :
    AnalyticAt ℝ (fun y => schurExtension P Q W (T y) lam (k y) (e y)) x ∧
    ∀ᶠ y in 𝓝 x, (compress Q Q ((lam+k y*e y/4) • 1-(W+k y • T y))).det≠0 := by
  let M : E → Matrix m m ℂ := fun y => (lam+k y*e y/4) • 1-(W+k y • T y)
  let G : E → Matrix n n ℂ := fun y => compress Q Q (M y)
  have hI : AnalyticAt ℝ (fun _ : E => (1:Matrix m m ℂ)) x := analyticAt_const
  have hM : AnalyticAt ℝ M x :=
    ((analyticAt_const.add ((hk.mul he).div_const)).smul hI).sub
      (analyticAt_const.add (hk.smul hT))
  have hG : AnalyticAt ℝ G x := compress_analytic Q Q hM
  have hG0 : G x=(lam-mu) • (1:Matrix n n ℂ) := by
    simp only [G,M,hk0,zero_mul,zero_div,add_zero,zero_smul,
      compress_sub,compress_smul,compress_one,hQQ,hWqq]
    module
  have hdet : (G x).det≠0 := by
    rw [hG0, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hgap
  have hGi := matrix_inv_analytic hG hdet
  have h4 : AnalyticAt ℝ (fun _ : E => (4:ℂ)) x := analyticAt_const
  have hIn : AnalyticAt ℝ (fun _ : E => (1:Matrix n n ℂ)) x := analyticAt_const
  refine ⟨?_, (matrix_det_analytic hG).continuousAt.eventually_ne hdet⟩
  exact ((he.smul hIn).sub (h4.smul (compress_analytic P P hT))).sub
    ((h4.mul hk).smul
      (matrix_mul_analytic (matrix_mul_analytic (compress_analytic P Q hT) hGi)
        (compress_analytic Q P hT)))

lemma inclusion_complete (f : Flux) (s : ℂ) (hs : s=1 ∨ s= -1) :
    inclusion f s*(inclusion f s).conjTranspose+
      inclusion f (-s)*(inclusion f (-s)).conjTranspose=1 := by
  rcases hs with rfl | rfl <;> ext ⟨i,a⟩ ⟨j,b⟩ <;> cases i <;> cases j
  all_goals
    by_cases h : a=b
    · subst b
      simp [inclusion, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, apply_ite (starRingEnd ℂ)]
      <;> field_simp [sqrt_two_ne]
      <;> ring_nf <;> norm_num [sqrt_two_sq]
    · simp [inclusion, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, apply_ite (starRingEnd ℂ), h, Ne.symm h]

lemma schur_singular_lift (P Q : Matrix m n ℂ) (M : Matrix m m ℂ)
    (hPP : P.conjTranspose*P=1) (hPQ : P.conjTranspose*Q=0)
    (hcomplete : P*P.conjTranspose+Q*Q.conjTranspose=1)
    (hG : (compress Q Q M).det≠0) (hS : (schur P Q M).det=0) : M.det=0 := by
  obtain ⟨v,hv,hvS⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hS
  let G := compress Q Q M
  let H := compress Q P M
  let y := P*ᵥv-Q*ᵥ(G⁻¹*ᵥ(H*ᵥv))
  have hPy : P.conjTranspose*ᵥy=v := by
    simp only [y, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPP, hPQ,
      Matrix.zero_mul, Matrix.one_mulVec, Matrix.zero_mulVec, sub_zero]
  have hy : y≠0 := by
    intro hy
    apply hv
    simpa [hy] using hPy.symm
  have hPMy : P.conjTranspose*ᵥ(M*ᵥy)=0 := by
    have heq : P.conjTranspose*ᵥ(M*ᵥy)=(schur P Q M)*ᵥv := by
      simp only [y, schur, G, H, compress, Matrix.mulVec_sub, Matrix.sub_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [heq,hvS]
  have hQMy : Q.conjTranspose*ᵥ(M*ᵥy)=0 := by
    have hGG : G*G⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG)
    change Q.conjTranspose*ᵥ(M*ᵥ(P*ᵥv-Q*ᵥ(G⁻¹*ᵥ(H*ᵥv))))=0
    simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [show Q.conjTranspose*(M*P)=H by simp [H,compress,Matrix.mul_assoc],
      show Q.conjTranspose*(M*(Q*(G⁻¹*H)))=G*G⁻¹*H by
        simp [G,compress,Matrix.mul_assoc]]
    rw [hGG,Matrix.one_mul,sub_self]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨y,hy,?_⟩
  calc
    M*ᵥy = (P*P.conjTranspose+Q*Q.conjTranspose)*ᵥ(M*ᵥy) := by
      rw [hcomplete,Matrix.one_mulVec]
    _ = 0 := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hPMy,hQMy,Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero]

end HarperSquare.StopProofs
