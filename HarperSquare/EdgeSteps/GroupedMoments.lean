import HarperSquare.EdgeSteps.GroupedIntensity
import HarperSquare.EdgeSteps.RadialProbability
import HarperSquare.ProveResults.RatePoissonComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Set Filter
namespace HarperSquare.EdgeSteps
open ProveResults

/-- Integrate the grouped cosine polynomial, preserving its common
constant and using the exact radial cosine moments. -/
lemma grouped_radial_integral (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (h0 : F 0 = 1)
    (a : ℝ) (ha : 0 ≤ a ∧ a < 1) (d : ℝ) (N : ℕ) :
    radialIntensityIntegral F a d N = 1-d^(2*N)+
      ∑ n ∈ Finset.range N, a^(n+1)*d^(n+1)*(1-d^(2*(N-(n+1))))*
        (diskCoefficient F (n+1)).re := by
  let R := fun k : ProveResults.Circle => (radialMap F hF a ha k).re
  have hR : Continuous R := Complex.continuous_re.comp (radialMap F hF a ha).continuous
  have hi (n : ℕ) : Integrable (fun k : ProveResults.Circle =>
      2*d^(n+1)*(1-d^(2*(N-(n+1))))*(R k*(fourier ((n+1:ℕ):ℤ) k).re))
      AddCircle.haarAddCircle :=
    (continuous_const.mul (hR.mul (Complex.continuous_re.comp
      (fourier ((n+1:ℕ):ℤ)).continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hic : Integrable (fun k : ProveResults.Circle => (1-d^(2*N))*R k)
      AddCircle.haarAddCircle := (continuous_const.mul hR).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hp (k : ProveResults.Circle) : truncatedIntensity d N k*R k =
      (1-d^(2*N))*R k+∑ n ∈ Finset.range N,
        2*d^(n+1)*(1-d^(2*(N-(n+1))))*(R k*(fourier ((n+1:ℕ):ℤ) k).re) := by
    rw [grouped_intensity_real,add_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    ring
  change (∫ k : ProveResults.Circle, truncatedIntensity d N k*R k ∂AddCircle.haarAddCircle) = _
  simp_rw [hp]
  rw [integral_add hic (integrable_finset_sum _ (fun n _ => hi n)),
    integral_const_mul,radial_density_mass F hF h0 a ha,mul_one,
    integral_finsetSum _ (fun n _ => hi n)]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_const_mul,radial_cosine_moment F hF a ha (n+1) (by omega)]
  ring

lemma diskCoefficient_sub (F G : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 1)) (n : ℕ) :
    diskCoefficient (F-G) n = diskCoefficient F n-diskCoefficient G n := by
  unfold diskCoefficient
  change (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z => F z-G z) 0 = _
  rw [iteratedDeriv_fun_sub (hF 0 (by simp)).contDiffAt (hG 0 (by simp)).contDiffAt]
  ring

/-- Proposition 9.1, Step 3: cancel the identical constant before
bounding the N-1 cosine terms. The last summand in range N is zero. -/
lemma grouped_radial_difference (F G : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 1)) (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (a : ℝ) (ha : 0 ≤ a ∧ a < 1) (d : ℝ) (hd : |d| < 1)
    (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hc : ∀ n : ℕ, 1 ≤ n → n ≤ N → ‖diskCoefficient (F-G) n‖ ≤ δ) :
    |radialIntensityIntegral F a d N-radialIntensityIntegral G a d N| ≤ N*δ := by
  rw [grouped_radial_integral F hF hF0 a ha d N,
    grouped_radial_integral G hG hG0 a ha d N]
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  have he (n : ℕ) :
      a^(n+1)*d^(n+1)*(1-d^(2*(N-(n+1))))*(diskCoefficient F (n+1)).re-
        a^(n+1)*d^(n+1)*(1-d^(2*(N-(n+1))))*(diskCoefficient G (n+1)).re =
      a^(n+1)*d^(n+1)*(1-d^(2*(N-(n+1))))*(diskCoefficient (F-G) (n+1)).re := by
    rw [diskCoefficient_sub F G hF hG,Complex.sub_re]
    ring
  simp_rw [he]
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        |a^(n+1)*d^(n+1)*(1-d^(2*(N-(n+1))))*(diskCoefficient (F-G) (n+1)).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range N, δ := by
      apply Finset.sum_le_sum
      intro n hn
      have hnN : n+1 ≤ N := by have := Finset.mem_range.mp hn; omega
      have hcoef := (Complex.abs_re_le_norm (diskCoefficient (F-G) (n+1))).trans (hc _ (by omega) hnN)
      have hp : 0 ≤ d^(2*(N-(n+1))) := by rw [pow_mul]; positivity
      have hp1 : d^(2*(N-(n+1))) ≤ 1 := by
        apply (le_abs_self _).trans
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg d) hd.le
      have hw : |a^(n+1)*d^(n+1)*(1-d^(2*(N-(n+1))))| ≤ 1 := by
        rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg ha.1,
          abs_of_nonneg (by linarith : 0 ≤ 1-d^(2*(N-(n+1))))]
        have ha1 : a^(n+1) ≤ 1 := pow_le_one₀ ha.1 ha.2.le
        have hd1 : |d|^(n+1) ≤ 1 := pow_le_one₀ (abs_nonneg d) hd.le
        have hprod := mul_le_mul ha1 hd1 (pow_nonneg (abs_nonneg d) _) (by norm_num : (0:ℝ) ≤ 1)
        have hprod0 : 0 ≤ a^(n+1)*|d|^(n+1) := mul_nonneg (pow_nonneg ha.1 _) (pow_nonneg (abs_nonneg d) _)
        nlinarith
      rw [abs_mul]
      exact (mul_le_mul hw hcoef (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans_eq (one_mul δ)
    _ = N*δ := by simp

end HarperSquare.EdgeSteps
