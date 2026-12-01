import HarperSquare.ProveWalk.LaurentExceptional
import HarperSquare.ProveWalk.AreaPullback

/-! Proposition 6.5, Step 2: apply polynomial elimination to
the actual localized coefficient certificate for the backward-node charts.
The pullback uses xi_plus=uz, xi_minus=z/u. -/
set_option autoImplicit false
noncomputable section
open Set
namespace HarperSquare.ProveWalk

lemma axial_parameter_exceptional_levels (f : Flux) (d : AxialParameters) (hd : d ≠ 0) :
    ∃ S : Finset ℂ, ∀ x ∉ S, x ≠ 0 → Set.Finite
      {p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ D f p.1 p.2 = 4*x ∧
        axialParameterValue d (axialCoordinates p) = 0} := by
  let P := (IsLocalization.Away.sec axialParameterDenom d).1
  have hP : P ≠ 0 := axialParameterNumerator_ne_zero d hd
  obtain ⟨N,R,hR,hRval⟩ := axial_exceptional_clearing P hP
  obtain ⟨S,hS⟩ := actual_generic_level_finite f R hR
  refine ⟨S,?_⟩
  intro x hx hx0
  apply (hS x hx hx0).subset
  intro p hp
  refine ⟨hp.1,hp.2.1,hp.2.2.1,?_⟩
  have hpa : p.1*p.2 ≠ 0 := mul_ne_zero hp.1 hp.2.1
  have hpb : p.2/p.1 ≠ 0 := div_ne_zero hp.2.1 hp.1
  have hn : MvPolynomial.eval ![p.1*p.2,p.2/p.1] P = 0 := by
    have he := hp.2.2.2
    change MvPolynomial.eval ![p.1*p.2,p.2/p.1] P /
      ((p.1*p.2)*(p.2/p.1))^(IsLocalization.Away.sec axialParameterDenom d).2 = 0 at he
    exact (div_eq_zero_iff.mp he).resolve_right
      (pow_ne_zero _ (mul_ne_zero hpa hpb))
  have he := hRval (Units.mk0 p.1 hp.1) (Units.mk0 p.2 hp.2.1)
  simpa only [Units.val_mk0,hn,mul_zero] using he

end HarperSquare.ProveWalk
