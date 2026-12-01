import HarperSquare.Core
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import HarperSquare.RowProofs.Algebra

noncomputable section
open Matrix
namespace HarperSquare.RowProofs

theorem norm_square_complex (a : ℂ) : star a*a = (‖a‖^2:ℝ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem normalized_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ζ : ℂ) (hζ : A.charpoly.eval ζ = 0) :
    ∃ v : ι → ℂ, A.mulVec v = ζ • v ∧ dotProduct (star v) v = 1 := by
  have hd : (ζ • (1 : Matrix ι ι ℂ)-A).det = 0 := by
    simpa only [Matrix.eval_charpoly, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal] using hζ
  obtain ⟨v,hv0,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have he : A.mulVec v = ζ • v := by
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero, eq_comm] using hv
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hx : x ≠ 0 := by simpa [x] using hv0
  have hn : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have hs : dotProduct (star v) v = (‖x‖:ℂ)^2 := by
    have hi : inner ℂ x x = (‖x‖:ℂ)^2 := inner_self_eq_norm_sq_to_K x
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
    change dotProduct v (star v) = (‖x‖:ℂ)^2 at hi
    rw [dotProduct_comm] at hi
    exact hi
  refine ⟨(‖x‖:ℂ)⁻¹ • v, ?_, ?_⟩
  · simp [Matrix.mulVec_smul, he, smul_smul, mul_comm]
  · simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      star_inv₀, Complex.star_def, Complex.conj_ofReal, hs]
    field_simp

theorem unitary_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.conjTranspose*A = 1) (v w : ι → ℂ) :
    dotProduct (star (A.mulVec v)) (A.mulVec w) = dotProduct (star v) w := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hA, Matrix.one_mulVec]

theorem eigenvectors_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.conjTranspose*A = 1) (ζ η : ℂ)
    (hζ : ‖ζ‖ = 1) (hne : ζ ≠ η) (v w : ι → ℂ)
    (hv : A.mulVec v = ζ • v) (hw : A.mulVec w = η • w) :
    dotProduct (star v) w = 0 := by
  have hp := unitary_pairing A hA v w
  rw [hv, hw] at hp
  simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hp
  have hz : ζ ≠ 0 := by intro h; simpa [h] using hζ
  have hc : star ζ*η-1 ≠ 0 := by
    rw [star_eq_inv_of_norm_one ζ hζ]
    intro h
    apply hne
    field_simp at h
    linear_combination -h
  have hh : (star ζ*η-1)*dotProduct (star v) w = 0 := by linear_combination hp
  exact (mul_eq_zero.mp hh).resolve_left hc

theorem finite_unitary_modes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.conjTranspose*A = 1) (s : Finset ℂ)
    (hc : s.card = Fintype.card ι)
    (hs : ∀ ζ ∈ s, A.charpoly.eval ζ = 0 ∧ ‖ζ‖ = 1) :
    ∃ mode : ℂ → ι → ℂ,
      (∀ ζ ∈ s, A.mulVec (mode ζ) = ζ • mode ζ) ∧
      (∀ ζ ∈ s, ∀ η ∈ s, dotProduct (star (mode ζ)) (mode η) =
        if ζ = η then 1 else 0) ∧
      (∀ v, ∑ ζ ∈ s, (dotProduct (star (mode ζ)) v) • mode ζ = v) := by
  classical
  choose V he hn using fun ζ : s => normalized_eigenvector A ζ (hs ζ ζ.property).1
  let W : s → EuclideanSpace ℂ ι := fun ζ => WithLp.toLp 2 (V ζ)
  have hon : Orthonormal ℂ W := by
    rw [orthonormal_iff_ite]
    intro ζ η
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    by_cases h : ζ = η
    · subst η
      simpa [W, dotProduct_comm] using hn ζ
    · have hne : (ζ:ℂ) ≠ (η:ℂ) := fun he => h (Subtype.ext he)
      simpa [W, h, dotProduct_comm] using eigenvectors_orthogonal A hA ζ η
        (hs ζ ζ.property).2 hne (V ζ) (V η) (he ζ) (he η)
  have hcard : Fintype.card s = Module.finrank ℂ (EuclideanSpace ℂ ι) := by
    simpa using hc
  let B := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  let mode : ℂ → ι → ℂ := fun ζ => if h : ζ ∈ s then V ⟨ζ,h⟩ else 0
  refine ⟨mode, ?_, ?_, ?_⟩
  · intro ζ hζ
    simpa [mode, hζ] using he ⟨ζ,hζ⟩
  · intro ζ hζ η hη
    have hh := (orthonormal_iff_ite.mp hon) ⟨ζ,hζ⟩ ⟨η,hη⟩
    simpa [mode, hζ, hη, W, EuclideanSpace.inner_eq_star_dotProduct,
      Subtype.ext_iff, dotProduct_comm] using hh
  · intro v
    have hh' : (∑ ζ : s, dotProduct (star (V ζ)) v • V ζ) = v := by
      funext i
      have hh := congrArg (fun x : EuclideanSpace ℂ ι => x i)
        (B.sum_repr' (WithLp.toLp 2 v))
      simpa [B, W, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hh
    rw [← Finset.sum_attach s (fun ζ => dotProduct (star (mode ζ)) v • mode ζ)]
    simpa [mode] using hh'

end HarperSquare.RowProofs
