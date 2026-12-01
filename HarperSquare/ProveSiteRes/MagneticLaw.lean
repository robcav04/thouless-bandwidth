import HarperSquare.ProveSiteRes.BlockKernel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set Matrix Polynomial ProbabilityTheory
namespace HarperSquare.ProveSiteRes

def magneticLaw (f : Flux) : Measure ℝ :=
  Measure.bind angleTorus (fun p => blockLaw f (p.1,p.2/f.q))

def magneticGreen (f : Flux) (z : ℂ) : ℂ :=
  ∫ s : ℝ, (z-s)⁻¹ ∂magneticLaw f

def magneticKernel (f : Flux) : Kernel (ℝ × ℝ) ℝ :=
  ⟨fun p => blockLaw f (p.1,p.2/f.q),
    (block_law_measurable f).comp (by fun_prop)⟩

instance magnetic_kernel_probability (f : Flux) : IsMarkovKernel (magneticKernel f) :=
  ⟨fun p => block_law_probability f (p.1,p.2/f.q)⟩

theorem magnetic_probability (f : Flux) : IsProbabilityMeasure (magneticLaw f) := by
  change IsProbabilityMeasure (magneticKernel f ∘ₘ angleTorus)
  infer_instance

theorem magnetic_integral (f : Flux) (F : ℝ → ℂ)
    (hi : Integrable F (magneticLaw f)) :
    (∫ s : ℝ, F s ∂magneticLaw f) =
      ∫ p : ℝ × ℝ, (∫ s : ℝ, F s ∂blockLaw f (p.1,p.2/f.q)) ∂angleTorus := by
  change (∫ s : ℝ, F s ∂(magneticKernel f ∘ₘ angleTorus)) = _
  change Integrable F (magneticKernel f ∘ₘ angleTorus) at hi
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi]
  rfl

theorem magnetic_supported (f : Flux) : magneticLaw f (Icc (-4:ℝ) 4)ᶜ = 0 := by
  have hm : Measurable (fun p : ℝ × ℝ => blockLaw f (p.1,p.2/f.q)) :=
    (block_law_measurable f).comp (by fun_prop)
  rw [magneticLaw,Measure.bind_apply (by measurability) hm.aemeasurable]
  have he (p : ℝ × ℝ) : blockLaw f (p.1,p.2/f.q) (Icc (-4:ℝ) 4)ᶜ = 0 :=
    block_law_supported f p.1 (p.2/f.q)
  simp only [he,lintegral_zero]

def spectralCompact (f : Flux) : Set ℝ := Icc (-4:ℝ) 4 ∩ fullSpectrum f

theorem spectral_compact (f : Flux) : IsCompact (spectralCompact f) := by
  apply isCompact_Icc.inter_right
  rw [prop1_spectrum]
  exact isClosed_le (P f).continuous.abs continuous_const

theorem block_spectral_supported (f : Flux) (a b : ℝ) :
    matrixLaw (Hblock f a b) (spectralCompact f)ᶜ = 0 := by
  rw [matrix_law_eigenvalues _ (Hblock_hermitian f a b)]
  simp only [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul]
  have he (i : Fin f.q) :
      Measure.dirac ((Hblock_hermitian f a b).eigenvalues i) (spectralCompact f)ᶜ = 0 := by
    have hm : (Hblock_hermitian f a b).eigenvalues i ∈ spectralCompact f :=
      ⟨abs_le.mp (block_eigenvalue_bound f a b i),block_eigenvalue_in_spectrum f a b i⟩
    simp [Measure.dirac_apply' _ (spectral_compact f).measurableSet.compl,hm]
  simp only [he,Finset.sum_const_zero,mul_zero]

theorem magnetic_spectral_supported (f : Flux) :
    magneticLaw f (spectralCompact f)ᶜ = 0 := by
  have hm : Measurable (fun p : ℝ × ℝ => blockLaw f (p.1,p.2/f.q)) :=
    (block_law_measurable f).comp (by fun_prop)
  rw [magneticLaw,Measure.bind_apply (spectral_compact f).measurableSet.compl hm.aemeasurable]
  have he (p : ℝ × ℝ) : blockLaw f (p.1,p.2/f.q) (spectralCompact f)ᶜ = 0 :=
    block_spectral_supported f p.1 (p.2/f.q)
  simp only [he,lintegral_zero]

theorem magnetic_cauchy_integrable (f : Flux) (z : ℂ)
    (hz : ¬ ∃ e ∈ fullSpectrum f, z = (e:ℂ)) :
    Integrable (fun s : ℝ => (z-s)⁻¹) (magneticLaw f) := by
  haveI := magnetic_probability f
  have hc : ContinuousOn (fun s : ℝ => (z-s)⁻¹) (spectralCompact f) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro s hs
    exact sub_ne_zero.mpr (fun he => hz ⟨s,hs.2,he⟩)
  obtain ⟨B,hB⟩ := (spectral_compact f).bddAbove_image hc.norm
  refine (integrable_const B).mono' (by fun_prop) ?_
  filter_upwards [mem_ae_iff.mpr (magnetic_spectral_supported f)] with s hs
  exact hB ⟨s,hs,rfl⟩

end HarperSquare.ProveSiteRes
