import HarperSquare.ProveWalk.TimePolynomial

/-! Proposition 6.5, Step 2: the entire cleared time equation
whose physical restriction is continued to the displaced momentum turn. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

def cayleyTimePolynomial (f : Flux) (v z s : ℂ) : ℂ :=
  s*Complex.I*(z*levelPolynomialEval v z (cayleyTracePolynomial f).derivative-
    (f.q:ℂ)*levelPolynomialEval v z (cayleyTracePolynomial f))+
    8*Complex.I*(f.q:ℂ)*v*(1-v^2)^(f.q-1)*z^f.q

lemma cayley_time_polynomial_factor (f : Flux) (v z s : ℂ)
    (hv : v ≠ 1) (hvm : v ≠ -1) (hz : z ≠ 0) :
    cayleyTimePolynomial f v z s =
      (z*(1-v^2))^f.q*(s*Dtheta f (control v) z+2*(f.q:ℂ)*r (control v)) := by
  have hden : 1-v^2 ≠ 0 := by
    rw [show 1-v^2 = (1-v)*(1+v) by ring]
    apply mul_ne_zero (sub_ne_zero.mpr hv.symm)
    intro he
    apply hvm
    linear_combination he
  have hpred : (1-v^2)^(f.q-1)*(1-v^2) = (1-v^2)^f.q := by
    rw [← pow_succ,Nat.sub_add_cancel f.q_pos]
  unfold cayleyTimePolynomial
  rw [cayleyTracePolynomial_z_derivative f v z hv hvm hz,LayerProofs.r_control v hv hvm]
  unfold Dtheta
  rw [mul_pow]
  field_simp [hden]
  rw [← hpred]
  ring

lemma cayley_time_polynomial_analytic (f : Flux) (a b c : ℂ → ℂ) (w : ℂ)
    (ha : AnalyticAt ℂ a w) (hb : AnalyticAt ℂ b w) (hc : AnalyticAt ℂ c w) :
    AnalyticAt ℂ (fun s => cayleyTimePolynomial f (a s) (b s) (c s)) w := by
  have hP := bivariate_polynomial_analytic (cayleyTracePolynomial f) a b w ha hb
  have hPz := bivariate_polynomial_analytic (cayleyTracePolynomial f).derivative a b w ha hb
  unfold cayleyTimePolynomial
  fun_prop

end HarperSquare.ProveWalk
