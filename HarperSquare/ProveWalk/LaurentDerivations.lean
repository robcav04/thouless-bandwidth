import HarperSquare.ProveWalk.PrimitiveConstantTerm

/-! Corollary B.3, final paragraph: the two logarithmic
coefficient operators satisfy the Leibniz rule and commute on the
iterated Laurent field. Their constant terms vanish in their own variables. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma formalLogDerivative_coeff {F : Type*} [Field F] (a : LaurentSeries F) (n : ℤ) :
    (formalLogDerivative F a).coeff n = (n:F)*a.coeff n := rfl

lemma formalLogDerivative_support {F : Type*} [Field F] (a : LaurentSeries F) :
    (formalLogDerivative F a).support ⊆ a.support := by
  intro n hn
  contrapose! hn
  have hz : a.coeff n = 0 := by simpa only [HahnSeries.mem_support,not_not] using hn
  rw [HahnSeries.mem_support,not_not,formalLogDerivative_coeff,hz,mul_zero]

lemma formalLogDerivative_mul {F : Type*} [Field F] (a b : LaurentSeries F) :
    formalLogDerivative F (a*b) = a*formalLogDerivative F b+b*formalLogDerivative F a := by
  rw [mul_comm b (formalLogDerivative F a)]
  ext n
  rw [HahnSeries.coeff_add,
    HahnSeries.coeff_mul_right' b.isPWO_support (formalLogDerivative_support b),
    HahnSeries.coeff_mul_left' a.isPWO_support (formalLogDerivative_support a)]
  simp only [formalLogDerivative_coeff,HahnSeries.coeff_mul]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have hsum := (Finset.mem_antidiagonal.mp hij).2.2
  rw [← hsum,Int.cast_add]
  ring

lemma formalLogDerivative_intCast {F : Type*} [Field F] (r : ℤ) :
    formalLogDerivative F (r:LaurentSeries F) = 0 := by
  ext n
  rw [formalLogDerivative_coeff]
  by_cases hn : n = 0
  · simp [hn]
  · have he : (r:LaurentSeries F) = HahnSeries.C (r:F) := by simp
    rw [he]
    change (n:F)*(HahnSeries.single (0:ℤ) (r:F)).coeff n = 0
    rw [HahnSeries.coeff_single_of_ne hn,mul_zero]

lemma coefficientLogDerivative_mul {F : Type*} [Field F]
    (a b : LaurentSeries (LaurentSeries F)) :
    (a*b).map (formalLogDerivative F) =
      a*b.map (formalLogDerivative F)+b*a.map (formalLogDerivative F) := by
  rw [mul_comm b (a.map (formalLogDerivative F))]
  have hsupport (a : LaurentSeries (LaurentSeries F)) :
      (a.map (formalLogDerivative F)).support ⊆ a.support := by
    intro n hn
    contrapose! hn
    have hz : a.coeff n = 0 := by simpa only [HahnSeries.mem_support,not_not] using hn
    rw [HahnSeries.mem_support,not_not,HahnSeries.map_coeff,hz,map_zero]
  apply HahnSeries.ext
  funext n
  rw [HahnSeries.coeff_add,
    HahnSeries.coeff_mul_right' b.isPWO_support (hsupport b),
    HahnSeries.coeff_mul_left' a.isPWO_support (hsupport a)]
  simp only [HahnSeries.map_coeff,HahnSeries.coeff_mul,map_sum,formalLogDerivative_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  ring

lemma logarithmicU_mul (a b : IteratedLaurent) :
    logarithmicU (a*b) = a*logarithmicU b+b*logarithmicU a := coefficientLogDerivative_mul a b

lemma logarithmicZ_mul (a b : IteratedLaurent) :
    logarithmicZ (a*b) = a*logarithmicZ b+b*logarithmicZ a := formalLogDerivative_mul a b

lemma logarithmic_derivations_commute (a : IteratedLaurent) :
    logarithmicU (logarithmicZ a) = logarithmicZ (logarithmicU a) := by
  apply HahnSeries.ext
  funext n
  change formalLogDerivative ℂ ((formalLogDerivative (LaurentSeries ℂ) a).coeff n) =
    (formalLogDerivative (LaurentSeries ℂ) (a.map (formalLogDerivative ℂ))).coeff n
  simp only [formalLogDerivative_coeff,HahnSeries.map_coeff]
  rw [formalLogDerivative_mul,formalLogDerivative_intCast]
  simp

end HarperSquare.ProveWalk
