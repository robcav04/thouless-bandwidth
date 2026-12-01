import HarperSquare.ProveResults.RatePolynomial
import HarperSquare.EdgeSteps.SquareGrouping

noncomputable section
open scoped ComplexConjugate
namespace HarperSquare.EdgeSteps
open ProveResults

/-- Proposition 9.1, Step 3: the common constant and the grouped cosine
coefficients. `fourier n + fourier (-n)` is twice cos(nβ). The final
range term n+1=N vanishes, leaving precisely degrees 1 through N-1. -/
lemma grouped_intensity (d : ℝ) (N : ℕ) (k : ProveResults.Circle) :
    (truncatedIntensity d N k:ℂ) = (1-(d:ℂ)^(2*N))+
      ∑ n ∈ Finset.range N,
        (d:ℂ)^(n+1)*(1-(d:ℂ)^(2*(N-(n+1))))*
          (fourier ((n+1:ℕ):ℤ) k+fourier (-((n+1:ℕ):ℤ)) k) := by
  let w : ℂ := (d:ℂ)
  have hdiag : (1-w^2)*(∑ j ∈ Finset.range N,
      w^(j+j)*fourier ((j:ℤ)-j) k) = 1-w^(2*N) := by
    simp only [sub_self,fourier_zero,ContinuousMap.one_apply,mul_one,
      show ∀ j : ℕ, j+j = 2*j by omega,pow_mul]
    have hh := geom_sum_mul_neg (w^2) N
    linear_combination hh
  have hrow (n : ℕ) : (1-w^2)*(∑ j ∈ Finset.range (N-(n+1)),
      (w^(j+n+1+j)*fourier (((j+n+1:ℕ):ℤ)-j) k+
        w^(j+(j+n+1))*fourier ((j:ℤ)-((j+n+1:ℕ):ℤ)) k)) =
        w^(n+1)*(1-w^(2*(N-(n+1))))*
          (fourier ((n+1:ℕ):ℤ) k+fourier (-((n+1:ℕ):ℤ)) k) := by
    have hf (j : ℕ) :
        w^(j+n+1+j)*fourier (((j+n+1:ℕ):ℤ)-j) k+
          w^(j+(j+n+1))*fourier ((j:ℤ)-((j+n+1:ℕ):ℤ)) k =
        (w^2)^j*(w^(n+1)*
          (fourier ((n+1:ℕ):ℤ) k+fourier (-((n+1:ℕ):ℤ)) k)) := by
      rw [show j+n+1+j = 2*j+(n+1) by omega,
        show j+(j+n+1) = 2*j+(n+1) by omega,
        show ((j+n+1:ℕ):ℤ)-j = ((n+1:ℕ):ℤ) by omega,
        show (j:ℤ)-((j+n+1:ℕ):ℤ) = -((n+1:ℕ):ℤ) by omega]
      simp only [pow_add,pow_mul]
      ring
    simp_rw [hf]
    rw [← Finset.sum_mul]
    have hh := geom_sum_mul_neg (w^2) (N-(n+1))
    have hh' : (1-w^2)*(∑ j ∈ Finset.range (N-(n+1)), (w^2)^j) =
        1-w^(2*(N-(n+1))) := by
      rw [pow_mul]
      linear_combination hh
    linear_combination (w^(n+1)*
      (fourier ((n+1:ℕ):ℤ) k+fourier (-((n+1:ℕ):ℤ)) k))*hh'
  rw [intensity_complex_square,geometricCircle_square,
    square_sum_by_difference]
  simp only [Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one]
  change (1-w^2)*_ = _
  rw [mul_add,hdiag,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  exact hrow n

lemma grouped_intensity_real (d : ℝ) (N : ℕ) (k : ProveResults.Circle) :
    truncatedIntensity d N k = (1-d^(2*N))+
      ∑ n ∈ Finset.range N,
        2*d^(n+1)*(1-d^(2*(N-(n+1))))*(fourier ((n+1:ℕ):ℤ) k).re := by
  have hh := congrArg Complex.re (grouped_intensity d N k)
  simp only [fourier_neg,map_neg] at hh
  simp only [Complex.ofReal_re,Complex.add_re,Complex.sub_re,Complex.one_re,
    Complex.re_sum,← Complex.ofReal_pow,← Complex.ofReal_sub,← Complex.ofReal_mul,
    Complex.mul_re,Complex.mul_im,Complex.sub_im,Complex.one_im,
    Complex.ofReal_im,Complex.conj_re,zero_mul,mul_zero,add_zero,sub_zero] at hh
  convert hh using 1
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  ring

end HarperSquare.EdgeSteps
