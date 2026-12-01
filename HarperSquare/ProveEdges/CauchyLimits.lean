import HarperSquare.ProveEdges.SlitResponse
import HarperSquare.ProveEdges.PeriodOne

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.ProveEdges

lemma scalar_mul_limUnder (F : ℝ → ℂ) (c L : ℂ) (hc : c ≠ 0)
    (ht : Tendsto (fun a => c*F a) atTop (𝓝 L)) : c*limUnder atTop F = L := by
  have hf : Tendsto F atTop (𝓝 (c⁻¹*L)) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using ht.const_mul c⁻¹
  rw [hf.limUnder_eq, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma upper_response_density_limit (f : Flux) (hq : 1 < f.q) (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun R : ℝ => (Real.pi*Complex.I:ℂ)⁻¹*
      ∫ x in (-R)..R, (g f x:ℂ)/(x-z)) atTop (𝓝 (upperEnergyResponse f z)) := by
  have hi := density_cauchy_integrable f hq z hz
  have ht := (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).const_mul
    ((Real.pi*Complex.I:ℂ)⁻¹)
  have he := tendsto_nhds_unique (upperEnergyResponse_limit f hq z hz)
    ((intervalIntegral_tendsto_integral (energy_inverse_integrable f hq z hz)
      tendsto_neg_atTop_atBot tendsto_id).const_mul ((f.q:ℂ)/(Real.pi*Complex.I)))
  rw [density_cauchy_energy_identity] at ht
  have he' : (Real.pi*Complex.I:ℂ)⁻¹*((f.q:ℂ)*
      ∫ E : ℝ, ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹) = upperEnergyResponse f z := by
    rw [he]
    ring
  rw [he'] at ht
  exact ht

def positiveResponse (f : Flux) (z : ℂ) : ℂ :=
  if f.q = 1 then 1 else continuedEnergyResponse f z

lemma positiveResponse_analytic (f : Flux) : AnalyticOnNhd ℂ (positiveResponse f) energySlit := by
  intro z hz
  change AnalyticAt ℂ (fun t => if f.q = 1 then 1 else continuedEnergyResponse f t) z
  by_cases hq : f.q = 1
  · simp only [if_pos hq]
    exact analyticAt_const
  · simpa only [if_neg hq] using
      continuedEnergyResponse_analytic f (by have := f.q_pos; omega) z hz

lemma positiveResponse_positive (f : Flux) : ∀ z ∈ energySlit, 0 < (positiveResponse f z).re := by
  by_cases hq : f.q = 1
  · simp only [positiveResponse, if_pos hq, Complex.one_re]
    exact fun _ _ => zero_lt_one
  · simpa only [positiveResponse, if_neg hq] using
      continuedEnergyResponse_positive f (by have := f.q_pos; omega)

lemma positiveResponse_real (f : Flux) (x : ℝ) : positiveResponse f x = (g f x:ℂ) := by
  by_cases hq : f.q = 1
  · simp only [positiveResponse, if_pos hq, period_one_density f hq, Complex.ofReal_one]
  · simp only [positiveResponse, if_neg hq, continuedEnergyResponse_real]

lemma positiveResponse_centre (f : Flux) : positiveResponse f 0 = 1 := by
  simpa only [Complex.ofReal_zero, prop1_centre, Complex.ofReal_one] using positiveResponse_real f 0

lemma positiveResponse_limits (f : Flux) (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun R : ℝ => (f.q:ℂ)/(Real.pi*Complex.I)*
      ∫ E in (-R)..R, ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹) atTop (𝓝 (positiveResponse f z)) ∧
    Tendsto (fun R : ℝ => (Real.pi*Complex.I:ℂ)⁻¹*
      ∫ x in (-R)..R, (g f x:ℂ)/(x-z)) atTop (𝓝 (positiveResponse f z)) ∧
    (1 < f.q → Integrable (fun E : ℝ => ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹)) := by
  by_cases hq : f.q = 1
  · simp only [positiveResponse, if_pos hq]
    obtain ⟨hE, hg⟩ := period_one_cauchy_limits f hq z hz
    exact ⟨hE, hg, fun h => by omega⟩
  · have hq' : 1 < f.q := by have := f.q_pos; omega
    simp only [positiveResponse, if_neg hq, continuedEnergyResponse_upper f z hz]
    exact ⟨upperEnergyResponse_limit f hq' z hz, upper_response_density_limit f hq' z hz,
      fun _ => energy_inverse_integrable f hq' z hz⟩

end HarperSquare.ProveEdges
