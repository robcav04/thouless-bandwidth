import HarperSquare.ProveResults.RateIntensity

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ComplexConjugate
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

lemma geometricCircle_square (d : ℝ) (N : ℕ) (k : Circle) :
    geometricCircle d N k * conj (geometricCircle d N k) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (d:ℂ)^(i+j)*fourier ((i:ℤ)-j) k := by
  simp only [geometricCircle, ContinuousMap.sum_apply, ContinuousMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, Complex.conj_ofReal]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add, sub_eq_add_neg, fourier_add, fourier_neg]
  ring

lemma intensity_complex_square (d : ℝ) (N : ℕ) (k : Circle) :
    (truncatedIntensity d N k:ℂ) =
      ((1-d^2:ℝ):ℂ)*(geometricCircle d N k * conj (geometricCircle d N k)) := by
  rw [Complex.mul_conj']
  simp only [truncatedIntensity, Complex.ofReal_mul, Complex.ofReal_pow]

end HarperSquare.ProveResults
