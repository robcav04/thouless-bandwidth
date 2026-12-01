import HarperSquare.Interfaces
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.ProveSiteRes

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [Nontrivial X]

theorem supported_four_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : μ (Icc (-4:ℝ) 4)ᶜ = 0) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun s : ℝ => (f s:ℂ)) μ := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (hf.norm.continuousOn :
    ContinuousOn (fun s : ℝ => ‖f s‖) (Icc (-4:ℝ) 4))
  refine (integrable_const B).mono' (by fun_prop) ?_
  filter_upwards [mem_ae_iff.mpr hs] with s hmem
  simpa only [Complex.norm_real] using hB ⟨s,hmem,rfl⟩

theorem polynomial_origin_identity (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : μ (Icc (-4:ℝ) 4)ᶜ = 0) (H : X →L[ℂ] X) (v : X)
    (hm : ∀ d : ℕ, (∫ s : ℝ, (s:ℂ)^d ∂μ) = inner ℂ v ((H^d) v)) (p : ℝ[X]) :
    (∫ s : ℝ, ((p.eval s:ℝ):ℂ) ∂μ) = inner ℂ v ((Polynomial.aeval H p) v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,Complex.ofReal_add,map_add,ContinuousLinearMap.add_apply,
      inner_add_right]
    rw [integral_add (supported_four_integrable μ hs _ p.continuous)
      (supported_four_integrable μ hs _ q.continuous),hp,hq]
  | monomial d r =>
    simp only [Polynomial.eval_monomial,Complex.ofReal_mul,Complex.ofReal_pow,
      integral_const_mul,Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,RCLike.real_smul_eq_coe_smul,
      inner_smul_right,hm]
    rw [← algebraMap_smul ℂ r ((H^d) v),RCLike.algebraMap_eq_ofReal,inner_smul_right]
    rfl

/-- A.1 Step 1, the spectral-theorem functional identity. Compact moment
identification extends to the continuous functional calculus by uniform
polynomial approximation and its spectral norm bound. -/
theorem continuous_origin_identity (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : μ (Icc (-4:ℝ) 4)ᶜ = 0) (H : X →L[ℂ] X) (v : X)
    (hH : IsSelfAdjoint H) (hH4 : ‖H‖ ≤ 4)
    (hm : ∀ d : ℕ, (∫ s : ℝ, (s:ℂ)^d ∂μ) = inner ℂ v ((H^d) v))
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ s : ℝ, (f s:ℂ) ∂μ) = inner ℂ v ((cfc f H) v) := by
  have happ (n : ℕ) : ∃ p : ℝ[X], ∀ s ∈ Icc (-4:ℝ) 4,
      |p.eval s-f s| < (1:ℝ)/(n+1) :=
    exists_polynomial_near_of_continuousOn (-4) 4 f hf.continuousOn _ (by positivity)
  choose p hp using happ
  have hspec (s : ℝ) (hspec : s ∈ spectrum ℝ H) : s ∈ Icc (-4:ℝ) 4 := by
    have hn := (spectrum.norm_le_norm_of_mem hspec).trans hH4
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hn)
  have hn (n : ℕ) : ‖Polynomial.aeval H (p n)-cfc f H‖ ≤ (1:ℝ)/(n+1) := by
    rw [← cfc_polynomial (p n) H hH,
      ← cfc_sub (p n).eval f H (p n).continuous.continuousOn hf.continuousOn]
    apply norm_cfc_le (by positivity)
    intro s hs'
    simpa only [Real.norm_eq_abs] using (hp n s (hspec s hs')).le
  have hOp : Tendsto (fun n => Polynomial.aeval H (p n)) atTop (𝓝 (cfc f H)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) hn tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (hf.norm.continuousOn :
    ContinuousOn (fun s : ℝ => ‖f s‖) (Icc (-4:ℝ) 4))
  have hbound : ∀ n : ℕ, ∀ᵐ s : ℝ ∂μ, ‖(((p n).eval s:ℝ):ℂ)‖ ≤ B+1 := by
    intro n
    filter_upwards [mem_ae_iff.mpr hs] with s hs'
    have hε : (1:ℝ)/(n+1) ≤ 1 := (div_le_one (by positivity)).mpr (by
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    have hh := hp n s hs'
    have hb := hB ⟨s,hs',rfl⟩
    rw [Complex.norm_real,Real.norm_eq_abs]
    change ‖f s‖ ≤ B at hb
    rw [Real.norm_eq_abs] at hb
    linarith [abs_sub_abs_le_abs_sub ((p n).eval s) (f s)]
  have hpoint : ∀ᵐ s : ℝ ∂μ, Tendsto (fun n : ℕ => (((p n).eval s:ℝ):ℂ)) atTop (𝓝 (f s:ℂ)) := by
    filter_upwards [mem_ae_iff.mpr hs] with s hs'
    have hh : Tendsto (fun n : ℕ => (p n).eval s) atTop (𝓝 (f s)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
        simpa only [Real.norm_eq_abs] using (hp n s hs').le) tendsto_one_div_add_atTop_nhds_zero_nat
    exact Complex.continuous_ofReal.tendsto _ |>.comp hh
  have hI := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : ℝ => B+1)
    (fun n => by fun_prop) (integrable_const _) hbound hpoint
  have hCont : Continuous (fun T : X →L[ℂ] X => inner ℂ v (T v)) := by fun_prop
  have hInner := (hCont.tendsto _).comp hOp
  have hpoly (n : ℕ) := polynomial_origin_identity μ hs H v hm (p n)
  simp only [Function.comp_def,← hpoly] at hInner
  exact tendsto_nhds_unique hI hInner

theorem polynomial_selfAdjoint (H : X →L[ℂ] X) (hH : IsSelfAdjoint H) (p : ℝ[X]) :
    IsSelfAdjoint (Polynomial.aeval H p) := by
  rw [← cfc_polynomial p H hH]
  exact cfc_predicate p.eval H

theorem continuous_polynomial_origin_identity (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : μ (Icc (-4:ℝ) 4)ᶜ = 0) (H : X →L[ℂ] X) (v : X)
    (hH : IsSelfAdjoint H) (hH4 : ‖H‖ ≤ 4)
    (hm : ∀ d : ℕ, (∫ s : ℝ, (s:ℂ)^d ∂μ) = inner ℂ v ((H^d) v))
    (p : ℝ[X]) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ s : ℝ, (f (p.eval s):ℂ) ∂μ) =
      inner ℂ v ((cfc f (Polynomial.aeval H p)) v) := by
  rw [continuous_origin_identity μ hs H v hH hH4 hm
    (fun s => f (p.eval s)) (hf.comp p.continuous),
    cfc_comp_polynomial p f H hf.continuousOn hH]

theorem complex_cfc_resolvent (H : X →L[ℂ] X) (hH : IsSelfAdjoint H)
    (z : ℂ) (hz : 0 < z.im) :
    cfc (fun w : ℂ => (z-w)⁻¹) H = Ring.inverse (z • (1 : X →L[ℂ] X)-H) := by
  have hd : ∀ w ∈ spectrum ℂ H, z-w ≠ 0 := by
    intro w hw he
    have hi := congrArg Complex.im (sub_eq_zero.mp he)
    rw [hH.im_eq_zero_of_mem_spectrum hw] at hi
    exact hz.ne' hi
  have hh := cfc_inv (f := fun w : ℂ => z-w) (a := H) hd
    (by fun_prop) hH.isStarNormal
  have he : cfc (fun w : ℂ => z-w) H = z • (1 : X →L[ℂ] X)-H := by
    calc
      _ = cfc (fun _ : ℂ => z) H-cfc (fun w : ℂ => w) H :=
        cfc_sub (fun _ : ℂ => z) (fun w : ℂ => w) H (by fun_prop) (by fun_prop)
      _ = _ := by rw [cfc_const z H hH.isStarNormal,cfc_id' ℂ H hH.isStarNormal,
        Algebra.algebraMap_eq_smul_one]
  exact hh.trans (congrArg Ring.inverse he)

theorem polynomial_test_transfer (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsμ : μ (Icc (-4:ℝ) 4)ᶜ = 0) (hsν : ν (Icc (-4:ℝ) 4)ᶜ = 0)
    (H : X →L[ℂ] X) (v : X) (hH : IsSelfAdjoint H) (hH4 : ‖H‖ ≤ 4)
    (hmμ : ∀ d : ℕ, (∫ s : ℝ, (s:ℂ)^d ∂μ) = inner ℂ v ((H^d) v))
    (p : ℝ[X]) (hp4 : ‖Polynomial.aeval H p‖ ≤ 4)
    (hmν : ∀ d : ℕ, (∫ s : ℝ, (s:ℂ)^d ∂ν) =
      inner ℂ v (((Polynomial.aeval H p)^d) v))
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ s : ℝ, f (p.eval s) ∂μ) = ∫ s : ℝ, f s ∂ν := by
  have hμ := continuous_polynomial_origin_identity μ hsμ H v hH hH4 hmμ p f hf
  have hν := continuous_origin_identity ν hsν (Polynomial.aeval H p) v
    (polynomial_selfAdjoint H hH p) hp4 hmν f hf
  have hc := hμ.trans hν.symm
  apply Complex.ofReal_injective
  have hrμ : (∫ s : ℝ, (f (p.eval s):ℂ) ∂μ) =
      Complex.ofReal (∫ s : ℝ, f (p.eval s) ∂μ) := integral_ofReal
  have hrν : (∫ s : ℝ, (f s:ℂ) ∂ν) = Complex.ofReal (∫ s : ℝ, f s ∂ν) := integral_ofReal
  exact hrμ.symm.trans (hc.trans hrν)

/-- A.1 Step 1: the Cauchy transform of the compactly identified origin
spectral law is its Hilbert-space resolvent element. Real and imaginary
parts are read through the continuous functional calculus. -/
theorem moment_resolvent_readout (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : μ (Icc (-4:ℝ) 4)ᶜ = 0) (H : X →L[ℂ] X) (v : X)
    (hH : IsSelfAdjoint H) (hH4 : ‖H‖ ≤ 4)
    (hm : ∀ d : ℕ, (∫ s : ℝ, (s:ℂ)^d ∂μ) = inner ℂ v ((H^d) v))
    (z : ℂ) (hz : 0 < z.im) :
    (∫ s : ℝ, (z-s)⁻¹ ∂μ) =
      inner ℂ v ((Ring.inverse (z • (1 : X →L[ℂ] X)-H)) v) := by
  let F : ℝ → ℂ := fun s => (z-s)⁻¹
  let r : ℝ → ℝ := fun s => (F s).re
  let i : ℝ → ℝ := fun s => (F s).im
  have hF : Continuous F := by
    apply Continuous.inv₀ (by fun_prop)
    intro s he
    have hi := congrArg Complex.im (sub_eq_zero.mp he)
    simp only [Complex.ofReal_im] at hi
    exact hz.ne' hi
  have hr : Continuous r := Complex.continuous_re.comp hF
  have hi : Continuous i := Complex.continuous_im.comp hF
  have hcr : Continuous (fun w : ℂ => (r w.re:ℂ)) := by fun_prop
  have hci : Continuous (fun w : ℂ => (i w.re:ℂ)) := by fun_prop
  have hdecomp : cfc (fun w : ℂ => (z-w)⁻¹) H =
      cfc r H+Complex.I • cfc i H := by
    have he : cfc (fun w : ℂ => (z-w)⁻¹) H =
        cfc (fun w : ℂ => (r w.re:ℂ)+Complex.I*(i w.re:ℂ)) H := by
      apply cfc_congr
      intro w hw
      have he := hH.mem_spectrum_eq_re hw
      rw [he]
      simp only [Complex.ofReal_re,r,i,F]
      simpa only [mul_comm] using (Complex.re_add_im ((z-(w.re:ℂ))⁻¹)).symm
    rw [he,cfc_add (a := H) (fun w : ℂ => (r w.re:ℂ))
      (fun w : ℂ => Complex.I*(i w.re:ℂ)) hcr.continuousOn
      ((continuous_const.mul hci).continuousOn),cfc_const_mul Complex.I (fun w : ℂ => (i w.re:ℂ)) H hci.continuousOn,
      ← cfc_real_eq_complex r hH,← cfc_real_eq_complex i hH]
  rw [← complex_cfc_resolvent H hH z hz,hdecomp,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,inner_add_right,inner_smul_right]
  rw [← continuous_origin_identity μ hs H v hH hH4 hm r hr,
    ← continuous_origin_identity μ hs H v hH hH4 hm i hi]
  have hpoint (s : ℝ) : (z-(s:ℂ))⁻¹ = (r s:ℂ)+Complex.I*(i s:ℂ) := by
    dsimp [r,i,F]
    simpa only [mul_comm] using (Complex.re_add_im ((z-(s:ℂ))⁻¹)).symm
  simp_rw [hpoint]
  rw [integral_add (supported_four_integrable μ hs r hr)
    ((supported_four_integrable μ hs i hi).const_mul Complex.I),integral_const_mul]

end HarperSquare.ProveSiteRes
