import HarperSquare.ProveSiteRes.FreeSquare
import HarperSquare.StopProofs.TickAlgebra
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.ProveSiteRes

def matrixLaw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Measure ℝ :=
  (n:ℝ≥0∞)⁻¹ • ∑ z ∈ A.charpoly.roots.toFinset,
    (A.charpoly.roots.count z:ℝ≥0∞) • Measure.dirac z.re

/-- A.1 Steps 1 and 3: multiplicities in the block spectral law are
exactly those in the finite-dimensional spectral theorem. -/
theorem matrix_law_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) : matrixLaw A =
      (n:ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (hA.eigenvalues i) := by
  classical
  have he := Finset.sum_multiset_map_count A.charpoly.roots
    (fun z : ℂ => (Measure.dirac z.re : Measure ℝ))
  simp only [← Nat.cast_smul_eq_nsmul ℝ≥0∞] at he
  rw [matrixLaw,← he,hA.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  congr 1

theorem matrix_law_probability {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    IsProbabilityMeasure (matrixLaw A) := by
  constructor
  rw [matrix_law_eigenvalues A hA]
  simp only [Measure.smul_apply,Measure.finset_sum_apply,Measure.dirac_apply_of_mem
    (mem_univ _),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp)

theorem matrix_law_integral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (F : ℝ → ℂ) :
    (∫ x : ℝ, F x ∂matrixLaw A) = (n:ℂ)⁻¹ * ∑ i : Fin n, F (hA.eigenvalues i) := by
  rw [matrix_law_eigenvalues A hA,integral_smul_measure,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]

theorem hermitian_trace_power {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (d : ℕ) :
    (A^d).trace = ∑ i : Fin n, (hA.eigenvalues i:ℂ)^d := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle]
  simp only [Unitary.coe_star_mul_self,one_mul,diagonal_pow,trace_diagonal]
  rfl

theorem matrix_law_moment {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (d : ℕ) :
    (∫ x : ℝ, (x:ℂ)^d ∂matrixLaw A) = (n:ℂ)⁻¹*(A^d).trace := by
  rw [matrix_law_integral A hA,hermitian_trace_power A hA]

/-- A.1 Step 3: the normalized block resolvent trace is the logarithmic
derivative of the characteristic polynomial, with all multiplicities. -/
theorem matrix_law_cauchy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (z : ℂ) (hz : A.charpoly.eval z ≠ 0) :
    (∫ s : ℝ, (z-s)⁻¹ ∂matrixLaw A) =
      (n:ℂ)⁻¹*(A.charpoly.derivative.eval z/A.charpoly.eval z) := by
  rw [matrix_law_integral A hA,hA.splits_charpoly.eval_derivative_div_eval_of_ne_zero hz,
    hA.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  simp only [Function.comp_def,Multiset.map_coe,Multiset.sum_coe,one_div]
  rfl

theorem block_eigenvalue_root (f : Flux) (a b : ℝ) (i : Fin f.q) :
    (Hblock f a b).charpoly.eval ((Hblock_hermitian f a b).eigenvalues i:ℂ) = 0 := by
  let hA := Hblock_hermitian f a b
  rw [hA.charpoly_eq,Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

theorem block_eigenvalue_in_spectrum (f : Flux) (a b : ℝ) (i : Fin f.q) :
    (Hblock_hermitian f a b).eigenvalues i ∈ fullSpectrum f := by
  rw [prop1_bloch_union]
  exact ⟨a,b,block_eigenvalue_root f a b i⟩

theorem block_charpoly_off_spectrum (f : Flux) (a b : ℝ) (z : ℂ)
    (hz : ¬ ∃ e ∈ fullSpectrum f, z = (e:ℂ)) : (Hblock f a b).charpoly.eval z ≠ 0 := by
  let hA := Hblock_hermitian f a b
  rw [hA.charpoly_eq,Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  intro he
  exact hz ⟨hA.eigenvalues i,block_eigenvalue_in_spectrum f a b i,sub_eq_zero.mp he⟩

theorem matrix_law_integrable {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (F : ℝ → ℂ) :
    Integrable F (matrixLaw A) := by
  rw [matrix_law_eigenvalues A hA]
  apply Integrable.smul_measure
  · exact integrable_finsetSum_measure.mpr (fun i _ => integrable_dirac (by finiteness))
  · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast hn.ne')

theorem matrix_law_real_moment {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (d : ℕ) :
    (∫ x : ℝ, x^d ∂matrixLaw A) = (n:ℝ)⁻¹*(A^d).trace.re := by
  have he := congrArg Complex.re (matrix_law_moment A hA d)
  have hir : (∫ x : ℝ, (x:ℂ)^d ∂matrixLaw A).re =
      ∫ x : ℝ, ((x:ℂ)^d).re ∂matrixLaw A :=
    (integral_re (matrix_law_integrable hn A hA _)).symm
  rw [hir] at he
  simpa only [← Complex.ofReal_pow,Complex.ofReal_re,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero] using he

theorem finite_unitary_norm {n : ℕ} [NeZero n]
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hA : A.adjoint*A = 1) : ‖A‖ ≤ 1 := by
  have hn := ContinuousLinearMap.norm_adjoint_comp_self A
  change ‖A.adjoint*A‖ = ‖A‖*‖A‖ at hn
  rw [hA,norm_one] at hn
  nlinarith [norm_nonneg A]

theorem block_operator_norm (f : Flux) (a b : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (Hblock f a b)‖ ≤ 4 := by
  letI : NeZero f.q := ⟨Nat.ne_of_gt f.q_pos⟩
  let U := Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (blockU f a)
  let V := Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (blockV f b)
  have hu : U.adjoint*U = 1 := by
    have h := congrArg (Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ))
      (StopProofs.blockU_unitary f a)
    change Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ)
      (star (blockU f a)*blockU f a) = _ at h
    simpa only [map_mul,map_star,map_one,ContinuousLinearMap.star_eq_adjoint] using h
  have hv : V.adjoint*V = 1 := by
    have h := congrArg (Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ))
      (StopProofs.blockV_unitary f b)
    change Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ)
      (star (blockV f b)*blockV f b) = _ at h
    simpa only [map_mul,map_star,map_one,ContinuousLinearMap.star_eq_adjoint] using h
  have hU := finite_unitary_norm U hu
  have hV := finite_unitary_norm V hv
  have hUa : ‖U.adjoint‖ ≤ 1 := by rw [← ContinuousLinearMap.star_eq_adjoint,norm_star]; exact hU
  have hVa : ‖V.adjoint‖ ≤ 1 := by rw [← ContinuousLinearMap.star_eq_adjoint,norm_star]; exact hV
  have h₁ := norm_add_le U V
  have h₂ := norm_add_le (U+V) U.adjoint
  have h₃ := norm_add_le (U+V+U.adjoint) V.adjoint
  have he : Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (Hblock f a b) =
      U+V+U.adjoint+V.adjoint := by
    change Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ)
      (blockU f a+blockV f b+star (blockU f a)+star (blockV f b)) = _
    simp only [map_add,map_star,ContinuousLinearMap.star_eq_adjoint,U,V]
  rw [he]
  linarith

theorem block_eigenvalue_bound (f : Flux) (a b : ℝ) (i : Fin f.q) :
    |(Hblock_hermitian f a b).eigenvalues i| ≤ 4 := by
  letI : NeZero f.q := ⟨Nat.ne_of_gt f.q_pos⟩
  let A := Hblock f a b
  let hA := Hblock_hermitian f a b
  have hs : (hA.eigenvalues i:ℂ) ∈ spectrum ℂ A := by
    rw [hA.spectrum_eq_image_range]
    exact ⟨hA.eigenvalues i,⟨i,rfl⟩,rfl⟩
  have he := AlgEquiv.spectrum_eq
    (Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ)).toAlgEquiv A
  rw [← he] at hs
  have hn := spectrum.norm_le_norm_of_mem hs
  have hb := hn.trans (block_operator_norm f a b)
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hb

theorem block_law_supported (f : Flux) (a b : ℝ) :
    matrixLaw (Hblock f a b) (Icc (-4:ℝ) 4)ᶜ = 0 := by
  rw [matrix_law_eigenvalues _ (Hblock_hermitian f a b)]
  simp only [Measure.smul_apply,Measure.finset_sum_apply,smul_eq_mul]
  have he : ∀ i : Fin f.q,
      Measure.dirac ((Hblock_hermitian f a b).eigenvalues i) (Icc (-4:ℝ) 4)ᶜ = 0 := by
    intro i
    rw [Measure.dirac_apply' _ (by measurability)]
    simp only [Set.indicator_apply,mem_compl_iff,mem_Icc,Pi.one_apply]
    rw [if_neg (not_not.mpr (abs_le.mp (block_eigenvalue_bound f a b i)))]
  simp only [he,Finset.sum_const_zero,mul_zero]

end HarperSquare.ProveSiteRes
