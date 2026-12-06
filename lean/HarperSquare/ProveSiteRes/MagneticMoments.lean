import HarperSquare.ProveSiteRes.LatticeReturns
import HarperSquare.BlockSteps.NorthTranslation

noncomputable section
open scoped Topology ENNReal ComplexConjugate LaurentPolynomial
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.ProveSiteRes

theorem magnetic_monomial_integrable (f : Flux) (d : ℕ) :
    Integrable (fun s : ℝ => (s:ℂ)^d) (magneticLaw f) := by
  haveI := magnetic_probability f
  refine (integrable_const ((4:ℝ)^d)).mono' (by fun_prop) ?_
  filter_upwards [mem_ae_iff.mpr (magnetic_supported f)] with s hs
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) d

theorem block_trace_power_bound (f : Flux) (a b : ℝ) (d : ℕ) :
    ‖((Hblock f a b)^d).trace‖ ≤ (f.q:ℝ)*4^d := by
  rw [hermitian_trace_power _ (Hblock_hermitian f a b)]
  calc
    _ ≤ ∑ i : Fin f.q, ‖((Hblock_hermitian f a b).eigenvalues i:ℂ)^d‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin f.q, (4:ℝ)^d := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (block_eigenvalue_bound f a b i) d
    _ = _ := by simp

theorem hermitian_trace_power_eq_of_charpoly {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (he : A.charpoly = B.charpoly) (d : ℕ) : (A^d).trace = (B^d).trace := by
  rw [hermitian_trace_power A hA,hermitian_trace_power B hB,
    (hA.eigenvalues_eq_eigenvalues_iff hB).mpr he]

theorem periodic_complex_average (F : ℝ → ℂ) (hc : Continuous F)
    (hp : Function.Periodic F (2*Real.pi)) (q : ℕ) (hq : 0 < q) :
    (∫ φ in (0:ℝ)..2*Real.pi, F ((q:ℝ)*φ)) = ∫ φ in (0:ℝ)..2*Real.pi, F φ := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [intervalIntegral.integral_comp_mul_left F hq0]
  have hh := hp.intervalIntegral_add_zsmul_eq (q:ℤ) 0
    (fun a b => hc.intervalIntegrable (μ := volume) a b)
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast] at hh
  rw [mul_zero,hh]
  simp only [smul_eq_mul,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [inv_mul_cancel_left₀ hqC]

/-- A.1 Step 3: a full wrap average b is the same as a full north
momentum average. The unitary magnetic-translation cycle makes the block
spectral trace 2π/q-periodic, as in the Section 2 setup. -/
theorem north_trace_average (f : Flux) (a : ℝ) (d : ℕ) :
    (∫ b : ℝ, ((Hblock f a (b/f.q))^d).trace ∂angleLaw) =
      ∫ b : ℝ, ((Hblock f a b)^d).trace ∂angleLaw := by
  let F : ℝ → ℂ := fun b => ((Hblock f a (b/f.q))^d).trace
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hc : Continuous F := by
    have hA := block_matrix_continuous f
    dsimp [F]
    unfold Matrix.trace
    fun_prop
  have hp : Function.Periodic F (2*Real.pi) := by
    intro b
    apply hermitian_trace_power_eq_of_charpoly _ _ (Hblock_hermitian f _ _) (Hblock_hermitian f _ _)
    exact BlockSteps.northBlock_wrap_periodic_charpoly f a b
  have hh := periodic_complex_average F hc hp f.q f.q_pos
  have he (b : ℝ) : F ((f.q:ℝ)*b) = ((Hblock f a b)^d).trace := by
    dsimp [F]
    rw [mul_div_cancel_left₀ b hq]
  simp_rw [he] at hh
  rw [angle_integral,angle_integral]
  exact congrArg (fun z : ℂ => (2*Real.pi:ℂ)⁻¹*z) hh.symm

theorem formal_trace_phase (f : Flux) (d : ℕ) (a b : ℝ) :
    ((Hblock f a b)^d).trace = energyPhaseEval a b (((energyFormalHarper f)^d).trace) := by
  rw [← energyFormalHarper_phase]
  rw [← Matrix.map_pow]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.map_apply,map_sum]

/-- A.1 Steps 1 and 3: normalized Bloch trace moments equal the origin
moments. Fourier orthogonality selects the constant cell coefficient and
magnetic translation identifies the q diagonal return amplitudes. -/
theorem magnetic_moments (f : Flux) (d : ℕ) :
    (∫ s : ℝ, (s:ℂ)^d ∂magneticLaw f) =
      ((squareHarper f)^d) (siteImpulse 0) (0,0) := by
  rw [magnetic_integral f _ (magnetic_monomial_integrable f d)]
  have he (p : ℝ × ℝ) :
      (∫ s : ℝ, (s:ℂ)^d ∂blockLaw f (p.1,p.2/f.q)) =
        (f.q:ℂ)⁻¹*((Hblock f p.1 (p.2/f.q))^d).trace :=
    matrix_law_moment _ (Hblock_hermitian f _ _) d
  simp_rw [he]
  rw [integral_const_mul]
  let F : ℝ × ℝ → ℂ := fun p => ((Hblock f p.1 (p.2/f.q))^d).trace
  have hi : Integrable F angleTorus := by
    refine (integrable_const ((f.q:ℝ)*4^d)).mono' ?_ ?_
    · have hA := block_matrix_continuous f
      apply Continuous.aestronglyMeasurable
      dsimp [F]
      unfold Matrix.trace
      fun_prop
    · exact Eventually.of_forall (fun p => block_trace_power_bound f p.1 (p.2/f.q) d)
  change (f.q:ℂ)⁻¹*(∫ p : ℝ × ℝ, F p ∂angleLaw.prod angleLaw) = _
  rw [integral_prod F hi]
  change (f.q:ℂ)⁻¹*(∫ a : ℝ, (∫ b : ℝ, ((Hblock f a (b/f.q))^d).trace ∂angleLaw) ∂angleLaw) = _
  simp_rw [north_trace_average,formal_trace_phase]
  rw [energy_phase_mean]
  simp only [Matrix.trace,Matrix.diag_apply,AddMonoidAlgebra.coeff_sum,Finsupp.finset_sum_apply]
  simp_rw [formal_diagonal_return]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hqC : (f.q:ℂ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  rw [inv_mul_cancel_left₀ hqC]

end HarperSquare.ProveSiteRes

