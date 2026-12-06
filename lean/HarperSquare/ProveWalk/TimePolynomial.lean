import HarperSquare.ProveWalk.CayleyPolynomial

/-! Proposition 6.5, Step 2: differentiate the cleared trace
in z. This clears the time equation before holomorphic continuation past
the stopped momenta, just as the level equation was cleared. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Polynomial Filter
namespace HarperSquare.ProveWalk

lemma cayleyTracePolynomial_z_derivative (f : Flux) (v z : ℂ)
    (hv : v ≠ 1) (hvm : v ≠ -1) (hz : z ≠ 0) :
    z*levelPolynomialEval v z (cayleyTracePolynomial f).derivative-
      (f.q:ℂ)*levelPolynomialEval v z (cayleyTracePolynomial f) =
        (z*(1-v^2))^f.q*z*deriv (D f (control v)) z := by
  let P := cayleyTracePolynomial f
  have hleft : HasDerivAt (fun y : ℂ => levelPolynomialEval v y P)
      (levelPolynomialEval v z P.derivative) z := by
    change HasDerivAt (fun y : ℂ => (P.map (Polynomial.evalRingHom v)).eval y)
      ((P.derivative.map (Polynomial.evalRingHom v)).eval z) z
    simpa only [Polynomial.derivative_map] using! (P.map (Polynomial.evalRingHom v)).hasDerivAt z
  have hd := (StopProofs.D_z_analytic f (control v) z hz).differentiableAt.hasDerivAt
  have hright := (((hasDerivAt_id z).mul_const (1-v^2)).pow f.q).mul hd
  have heq : (fun y : ℂ => levelPolynomialEval v y P) =ᶠ[𝓝 z]
      (fun y => (y*(1-v^2))^f.q*D f (control v) y) := by
    filter_upwards [continuous_id.continuousAt.eventually_ne hz] with y hy
    exact cayleyTracePolynomial_eval f v y hv hvm hy
  have he := (hleft.congr_of_eventuallyEq heq.symm).unique hright
  have hq : f.q-1+1 = f.q := Nat.sub_add_cancel f.q_pos
  have hpow : (z*(1-v^2))^(f.q-1)*(z*(1-v^2)) = (z*(1-v^2))^f.q := by
    rw [← pow_succ,hq]
  change levelPolynomialEval v z P.derivative =
    (f.q:ℂ)*(z*(1-v^2))^(f.q-1)*(1*(1-v^2))*D f (control v) z+
      (z*(1-v^2))^f.q*deriv (D f (control v)) z at he
  change z*levelPolynomialEval v z P.derivative-(f.q:ℂ)*levelPolynomialEval v z P = _
  rw [he,cayleyTracePolynomial_eval f v z hv hvm hz]
  linear_combination (f.q:ℂ)*D f (control v) z*hpow

end HarperSquare.ProveWalk
