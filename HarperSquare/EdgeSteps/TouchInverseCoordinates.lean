import HarperSquare.ProveEdges.PolynomialEdgeFactor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Polynomial Filter Set
namespace HarperSquare.EdgeSteps

/-- Corollary 9.6(ii), the quadratic calculation already used in
Proposition 9.2: factor 1-s*p/4=(y-E)^2*A(y), A(E)=abs(p''(E)/4)/2>0,
then invert the signed coordinate (y-E)*sqrt(A(y)). -/
lemma quadratic_real_inverse (p : ℝ[X]) (s E : ℝ) (hs : s = -1 ∨ s = 1)
    (hlevel : p.eval E = 4*s) (hder : p.derivative.eval E = 0)
    (hcurv : s*p.derivative.derivative.eval E < 0) :
    ∃ v : ℝ → ℝ, v 0 = E ∧
      HasDerivAt v (Real.sqrt (|p.derivative.derivative.eval E/4|/2))⁻¹ 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, p.eval (v t) = 4*s*(1-t^2) ∧
        (0 < t → E < v t) ∧ (t < 0 → v t < E) := by
  obtain ⟨h,hfac,hval⟩ := ProveEdges.polynomial_quadratic_factor p E
  let d := |p.derivative.derivative.eval E/4|
  have hdd : p.derivative.derivative.eval E ≠ 0 := by
    intro hz; rw [hz,mul_zero] at hcurv; exact lt_irrefl 0 hcurv
  have hd : 0 < d := abs_pos.mpr (div_ne_zero hdd (by norm_num))
  let A := fun y : ℝ => -s*h.eval y/4
  have hAE : A E = d/2 := by
    dsimp [A,d]
    rw [hval]
    rcases hs with rfl|rfl
    · have hp : 0 < p.derivative.derivative.eval E := by nlinarith
      rw [abs_of_pos (div_pos hp (by norm_num))]; ring
    · have hn : p.derivative.derivative.eval E < 0 := by simpa using hcurv
      rw [abs_of_neg (div_neg_of_neg_of_pos hn (by norm_num))]; ring
  have hApos : 0 < A E := by rw [hAE]; positivity
  have hAc : Continuous A := (continuous_const.mul h.continuous).div_const 4
  let U := fun y : ℝ => (y-E)*Real.sqrt (A y)
  have hU0 : U E = 0 := by simp [U]
  have hUd : HasStrictDerivAt U (Real.sqrt (A E)) E := by
    have hA := ((h.hasStrictDerivAt E).const_mul (-s)).div_const 4
    have hS := (Real.hasStrictDerivAt_sqrt hApos.ne').comp E hA
    have hsub : HasStrictDerivAt (fun y : ℝ => y-E) 1 E :=
      (hasStrictDerivAt_id E).sub_const E
    convert! hsub.fun_mul hS using 1 <;> simp [U,Function.comp_def]
  have hSpos : 0 < Real.sqrt (A E) := Real.sqrt_pos.mpr hApos
  let v := hUd.localInverse U (Real.sqrt (A E)) E hSpos.ne'
  have hv0 : v 0 = E := by
    have hh := (hUd.eventually_left_inverse hSpos.ne').self_of_nhds
    simpa only [hU0] using hh
  have hvd : HasDerivAt v (Real.sqrt (A E))⁻¹ 0 := by
    simpa only [hU0] using (hUd.to_localInverse hSpos.ne').hasDerivAt
  refine ⟨v,hv0,by simpa only [hAE] using hvd,?_⟩
  have hright : ∀ᶠ t : ℝ in 𝓝 0, U (v t) = t := by
    simpa only [hU0] using hUd.eventually_right_inverse hSpos.ne'
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 < A (v t) := by
    have ht := hAc.continuousAt.tendsto.comp hvd.continuousAt.tendsto
    have hp : 0 < A (v 0) := by rw [hv0]; exact hApos
    exact ht.eventually (Ioi_mem_nhds hp)
  have hfactor (y : ℝ) : 1-s*(p.eval y/4) = (y-E)^2*A y := by
    have he := congrArg (fun q : ℝ[X] => q.eval y) hfac
    simp only [hlevel,hder,C_0,zero_mul,add_zero,eval_add,eval_C,eval_mul,
      eval_pow,eval_sub,eval_X] at he
    rcases hs with rfl|rfl <;> dsimp [A] <;> nlinarith
  filter_upwards [hright,hnear] with t ht hAt
  have hsq : t^2 = 1-s*(p.eval (v t)/4) := by
    conv_lhs => rw [← ht]
    dsimp only [U]
    rw [mul_pow,Real.sq_sqrt hAt.le,← hfactor]
  refine ⟨?_,?_,?_⟩
  · rcases hs with rfl|rfl <;> nlinarith
  · intro hp
    have hS := Real.sqrt_pos.mpr hAt
    have hh : (v t-E)*Real.sqrt (A (v t)) = t := ht
    nlinarith
  · intro hn
    have hS := Real.sqrt_pos.mpr hAt
    have hh : (v t-E)*Real.sqrt (A (v t)) = t := ht
    nlinarith

end HarperSquare.EdgeSteps
