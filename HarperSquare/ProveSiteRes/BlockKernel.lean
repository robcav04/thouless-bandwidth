import HarperSquare.ProveSiteRes.BlockSpectral
import HarperSquare.FoldProofs.MomentKernelMeasure

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.ProveSiteRes

def blockLaw (f : Flux) (p : ℝ × ℝ) : Measure ℝ :=
  matrixLaw (Hblock f p.1 p.2)

def normalizedBlockLaw (f : Flux) (p : ℝ × ℝ) : Measure ℝ :=
  Measure.map (fun x : ℝ => x/4) (blockLaw f p)

theorem block_law_probability (f : Flux) (p : ℝ × ℝ) :
    IsProbabilityMeasure (blockLaw f p) :=
  matrix_law_probability f.q_pos _ (Hblock_hermitian f p.1 p.2)

theorem normalized_block_probability (f : Flux) (p : ℝ × ℝ) :
    IsProbabilityMeasure (normalizedBlockLaw f p) := by
  haveI := block_law_probability f p
  unfold normalizedBlockLaw
  infer_instance

theorem normalized_block_supported (f : Flux) (p : ℝ × ℝ) :
    normalizedBlockLaw f p closedBandᶜ = 0 := by
  rw [normalizedBlockLaw,Measure.map_apply (by fun_prop) (by unfold closedBand; measurability)]
  have he : (fun x : ℝ => x/4) ⁻¹' closedBandᶜ = (Icc (-4:ℝ) 4)ᶜ := by
    ext x
    simp only [mem_preimage,mem_compl_iff,closedBand,mem_Icc]
    apply not_congr
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  rw [he]
  exact block_law_supported f p.1 p.2

theorem block_matrix_continuous (f : Flux) :
    Continuous (fun p : ℝ × ℝ => Hblock f p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [Hblock,Matrix.add_apply,Matrix.conjTranspose_apply,blockU,blockV,
    Matrix.diagonal_apply]
  split_ifs <;> (try dsimp only [phase]) <;> fun_prop

theorem normalized_block_moment (f : Flux) (p : ℝ × ℝ) (d : ℕ) :
    (∫ x : ℝ, x^d ∂normalizedBlockLaw f p) =
      (f.q:ℝ)⁻¹*((Hblock f p.1 p.2)^d).trace.re/4^d := by
  rw [normalizedBlockLaw,integral_map (by fun_prop) (by fun_prop)]
  simp only [div_pow]
  rw [integral_div]
  rw [blockLaw,matrix_law_real_moment f.q_pos _ (Hblock_hermitian f p.1 p.2)]

/-- A.1 Step 3: the finite-block spectral law is a measurable probability
kernel. Its compact support and trace moments reduce this to polynomial
approximation; no choice of eigenvalue labels is required. -/
theorem normalized_block_measurable (f : Flux) : Measurable (normalizedBlockLaw f) := by
  letI (p : ℝ × ℝ) : IsFiniteMeasure (normalizedBlockLaw f p) := by
    haveI := normalized_block_probability f p
    infer_instance
  apply FoldProofs.measurable_measure_of_moments _ (normalized_block_supported f)
  intro d
  simp_rw [normalized_block_moment]
  have hc : Continuous (fun p : ℝ × ℝ => ((Hblock f p.1 p.2)^d).trace.re) := by
    have hA := block_matrix_continuous f
    unfold Matrix.trace
    fun_prop
  exact (hc.const_mul (f.q:ℝ)⁻¹ |>.div_const (4^d)).measurable

theorem block_law_measurable (f : Flux) : Measurable (blockLaw f) := by
  have he (p : ℝ × ℝ) : blockLaw f p =
      Measure.map (fun x : ℝ => 4*x) (normalizedBlockLaw f p) := by
    rw [normalizedBlockLaw,Measure.map_map (by fun_prop) (by fun_prop)]
    have hf : (fun x : ℝ => 4*x) ∘ (fun x : ℝ => x/4) = id := by funext x; dsimp; ring
    rw [hf,Measure.map_id]
  rw [show blockLaw f = (fun p => Measure.map (fun x : ℝ => 4*x)
    (normalizedBlockLaw f p)) from funext he]
  exact (Measure.measurable_map _ (by fun_prop)).comp (normalized_block_measurable f)

end HarperSquare.ProveSiteRes
