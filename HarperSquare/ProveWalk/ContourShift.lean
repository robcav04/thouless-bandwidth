import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! Proposition 6.5, Step 2: Cauchy's theorem preserves
the summed elapsed time when the vertical sides pair under a permutation. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Complex Set
namespace HarperSquare.ProveWalk

lemma rectangle_contour_shift (S : ℂ → ℂ) (L h : ℝ)
    (hS : ∀ z : ℂ, z.re ∈ uIcc 0 L → z.im ∈ uIcc 0 h → DifferentiableAt ℂ S z)
    (hside : ∀ y ∈ uIcc (0:ℝ) h, S ((L:ℂ)+y*I) = S (y*I)) :
    (∫ k in (0:ℝ)..L, S ((k:ℂ)+h*I)) = ∫ k in (0:ℝ)..L, S k := by
  have hd : DifferentiableOn ℂ S ((uIcc ((0:ℂ)).re ((L:ℂ)+h*I).re) ×ℂ
      (uIcc ((0:ℂ)).im ((L:ℂ)+h*I).im)) := by
    intro z hz
    apply (hS z ?_ ?_).differentiableWithinAt
    · simpa using hz.1
    · simpa using hz.2
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn S 0 ((L:ℂ)+h*I) hd
  simp only [Complex.zero_re,Complex.zero_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add,Complex.ofReal_zero] at hc
  have he : (∫ y in (0:ℝ)..h, S ((L:ℂ)+y*I)) = ∫ y in (0:ℝ)..h, S (y*I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    exact hside y hy
  rw [he] at hc
  have hz : (∫ k in (0:ℝ)..L, S k)-(∫ k in (0:ℝ)..L, S ((k:ℂ)+h*I)) = 0 := by
    simpa only [zero_mul,add_zero,add_sub_cancel_right] using hc
  exact (sub_eq_zero.mp hz).symm

lemma summed_endpoint_sides {ι : Type*} [Fintype ι] (F : ι → ℂ → ℂ)
    (σ : Equiv.Perm ι) (L : ℝ) (z : ℂ)
    (he : ∀ i, F i (z+L) = F (σ i) z) :
    (∑ i, F i (z+L)) = ∑ i, F i z := by
  simp_rw [he]
  exact Equiv.sum_comp σ (fun i => F i z)

end HarperSquare.ProveWalk
