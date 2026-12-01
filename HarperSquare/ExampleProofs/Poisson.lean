import HarperSquare.Reduction
import Mathlib.Analysis.Complex.Poisson

noncomputable section
open scoped ComplexConjugate
open MeasureTheory Set Filter
namespace HarperSquare.ExampleProofs

def poissonKernelGain (A k : ℝ) : ℝ :=
  A/(Real.cos (k/2)^2+A^2*Real.sin (k/2)^2)

theorem phase_nat (n : ℕ) (k : ℝ) : phase ((n:ℝ)*k)=phase k^n := by
  simp only [phase,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem poisson_nat (w : ℝ) (hw : |w|<1) (n : ℕ) :
    (2*Real.pi:ℂ)⁻¹ * ∫ k in (0:ℝ)..2*Real.pi,
      phase ((n:ℝ)*k)*(poissonKernel 0 (w:ℂ) (phase k):ℂ) = (w:ℂ)^n := by
  have hf : DiffContOnCl ℂ (fun z : ℂ => z^n) (Metric.ball 0 1) :=
    (differentiable_id.pow n).diffContOnCl
  have hw' : (w:ℂ) ∈ Metric.ball 0 1 := by
    simpa [Metric.mem_ball,dist_zero_right] using hw
  have hh := hf.circleAverage_poissonKernel_smul hw'
  rw [Real.circleAverage_def] at hh
  convert hh using 1
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1
  apply intervalIntegral.integral_congr
  intro k hk
  dsimp only
  rw [phase_nat]
  simp [Pi.smul_apply,Complex.real_smul,circleMap,phase,mul_comm]

theorem gain_kernel (A k : ℝ) (hA : 0<A) :
    poissonKernel 0 (((A-1)/(A+1):ℝ):ℂ) (phase k) = poissonKernelGain A k := by
  let w := (A-1)/(A+1)
  have hp : ‖phase k‖=1 := by simp [phase]
  have hn : ‖phase k-(w:ℂ)‖^2=1+w^2-2*w*Real.cos k := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
    simp [Complex.normSq_eq_norm_sq,hp,Complex.mul_re,phase,
      Complex.exp_mul_I,Complex.cos_ofReal_re]
    ring
  have hc : Real.cos k=Real.cos (k/2)^2-Real.sin (k/2)^2 := by
    have hh := Real.cos_two_mul (k/2)
    rw [show 2*(k/2)=k by ring] at hh
    nlinarith [Real.sin_sq_add_cos_sq (k/2)]
  have hden : 0<Real.cos (k/2)^2+A^2*Real.sin (k/2)^2 := by
    by_cases hh : Real.sin (k/2)=0
    · have := Real.sin_sq_add_cos_sq (k/2)
      simp only [hh] at this
      simp only [hh,zero_pow (by decide : 2≠0),mul_zero,add_zero]
      nlinarith
    · positivity
  have hsum : A+1 ≠ 0 := by linarith
  have hunit := Real.sin_sq_add_cos_sq (k/2)
  have he : 1+w^2-2*w*Real.cos k=
      4*(Real.cos (k/2)^2+A^2*Real.sin (k/2)^2)/(A+1)^2 := by
    dsimp [w]
    rw [hc]
    field_simp [hsum]
    nlinarith [congrArg (fun u : ℝ => A^2*u) hunit]
  have hnum : 1-w^2=4*A/(A+1)^2 := by
    dsimp [w]
    field_simp [hsum]
    ring
  unfold poissonKernel
  simp only [sub_zero,hp,one_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hn,he,hnum]
  dsimp [poissonKernelGain]
  field_simp [hsum,hden.ne']
  <;> ring

theorem gain_harmonic (A : ℝ) (hA : 0<A) (ell : ℤ) :
    (2*Real.pi:ℂ)⁻¹ * ∫ k in (0:ℝ)..2*Real.pi,
      phase (-(ell:ℝ)*k)*(poissonKernelGain A k:ℂ) = (((A-1)/(A+1):ℝ):ℂ)^ell.natAbs := by
  let w := (A-1)/(A+1)
  have hw : |w|<1 := by
    rw [abs_lt]
    constructor <;> dsimp [w]
    · rw [lt_div_iff₀ (by linarith : 0<A+1)]; linarith
    · rw [div_lt_iff₀ (by linarith : 0<A+1)]; linarith
  cases ell with
  | ofNat n =>
    have hh := congrArg conj (poisson_nat w hw n)
    dsimp only [w] at hh
    simp_rw [gain_kernel A _ hA] at hh
    simp only [map_mul,map_inv₀,map_pow,map_ofNat,Complex.conj_ofReal,
      ← intervalIntegral.intervalIntegral_conj,phase_conjugate] at hh
    simpa [gain_kernel A _ hA,Int.natAbs_natCast,Int.cast_natCast,
      neg_mul,w] using hh
  | negSucc n =>
    have hh := poisson_nat w hw (n+1)
    dsimp only [w] at hh
    simp_rw [gain_kernel A _ hA] at hh
    simpa [gain_kernel A _ hA,Int.natAbs_negSucc,Int.cast_negSucc,
      neg_neg,w] using hh

theorem rectangle_swap (f : ℝ → ℝ → ℂ) (hf : Continuous (Function.uncurry f))
    (p : ℝ) (hp : 0≤p) :
    (∫ u in (0:ℝ)..p, ∫ v in (0:ℝ)..p, f u v)=
      ∫ v in (0:ℝ)..p, ∫ u in (0:ℝ)..p, f u v := by
  simp_rw [intervalIntegral.integral_of_le hp]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

end HarperSquare.ExampleProofs
