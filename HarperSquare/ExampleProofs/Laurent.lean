import HarperSquare.ExampleProofs.Algebra

noncomputable section
open Matrix Polynomial
open scoped LaurentSeries RatFunc
namespace HarperSquare.ExampleProofs

theorem constant_laurent (v : ℂ) :
    algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (RatFunc.C v) =
      HahnSeries.single 0 v := by
  change (((Polynomial.C v : Polynomial ℂ) : RatFunc ℂ) : LaurentSeries ℂ) = _
  rw [← RatFunc.coe_coe]
  simp [Polynomial.coe_C,HahnSeries.C_apply]

end HarperSquare.ExampleProofs
