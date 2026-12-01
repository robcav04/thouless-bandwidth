import HarperSquare.Reduction
import HarperSquare.ExampleProofs.Laurent
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

noncomputable section
open scoped ComplexConjugate LaurentSeries RatFunc Topology
open Matrix Polynomial MeasureTheory Set Filter
namespace HarperSquare.ExampleProofs

theorem balanced_monomial (a b : ℂ) (i j : ℕ) :
    CT ((RatFunc.C a*RatFunc.X^2)^i*(RatFunc.C b/RatFunc.X^2)^j)=
      if i=j then a^i*b^j else 0 := by
  unfold CT ratCoeff
  change (algebraMap (RatFunc ℂ) (LaurentSeries ℂ) _).coeff 0=_
  simp only [map_mul,map_pow,map_div₀,map_inv₀,ExampleProofs.constant_laurent,RatFunc.coe_X,
    div_eq_mul_inv,HahnSeries.single_pow,HahnSeries.inv_single,HahnSeries.single_mul_single,
    HahnSeries.coeff_single]
  simp only [nsmul_eq_mul,zero_add,mul_one]
  norm_num only [Nat.cast_ofNat]
  split_ifs <;> try ring <;> omega

theorem CT_scalar (c : ℂ) (F : RatFunc ℂ) :
    CT (RatFunc.C c*F)=c*CT F := by
  unfold CT ratCoeff
  change (algebraMap (RatFunc ℂ) (LaurentSeries ℂ) _).coeff 0=_
  rw [map_mul,ExampleProofs.constant_laurent,HahnSeries.single_zero_mul_eq_smul]
  simp

theorem CT_sum {ι : Type*} (s : Finset ι) (F : ι→RatFunc ℂ) :
    CT (∑ i∈s,F i)=∑ i∈s,CT (F i) := by
  simp only [CT,ratCoeff,map_sum,HahnSeries.coeff_sum]

theorem CT_balanced_binomial (a b c e : ℂ) (d : ℕ) :
    CT (((RatFunc.C a*RatFunc.X^2+RatFunc.C b)*
      (RatFunc.C c/RatFunc.X^2+RatFunc.C e))^d)=
      ∑ i∈Finset.range (d+1), (Nat.choose d i:ℂ)^2*(a*c)^i*(b*e)^(d-i) := by
  rw [mul_pow,add_pow,add_pow,Finset.sum_mul]
  simp_rw [Finset.mul_sum,CT_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hterm (j : ℕ) :
      CT (((RatFunc.C a*RatFunc.X^2)^i*RatFunc.C b^(d-i)*(d.choose i:RatFunc ℂ))*
        ((RatFunc.C c/RatFunc.X^2)^j*RatFunc.C e^(d-j)*(d.choose j:RatFunc ℂ)))=
      if i=j then (d.choose i:ℂ)*(d.choose j:ℂ)*b^(d-i)*e^(d-j)*a^i*c^j else 0 := by
    have heq : ((RatFunc.C a*RatFunc.X^2)^i*RatFunc.C b^(d-i)*(d.choose i:RatFunc ℂ))*
        ((RatFunc.C c/RatFunc.X^2)^j*RatFunc.C e^(d-j)*(d.choose j:RatFunc ℂ))=
        RatFunc.C ((d.choose i:ℂ)*(d.choose j:ℂ)*b^(d-i)*e^(d-j))*
          ((RatFunc.C a*RatFunc.X^2)^i*(RatFunc.C c/RatFunc.X^2)^j) := by
      simp only [map_mul,map_pow,map_natCast]
      ring
    rw [heq,CT_scalar,balanced_monomial]
    split_ifs <;> simp_all <;> ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp only [if_true]
    ring
  · intro j hj hji
    simp [Ne.symm hji]
  · exact fun hn => (hn hi).elim

end HarperSquare.ExampleProofs
