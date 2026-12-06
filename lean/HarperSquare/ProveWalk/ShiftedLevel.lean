import HarperSquare.ProveWalk.StripLevel

/-! Proposition 6.5, Step 2: cancel the cleared factor off
the real stops, obtaining the actual torus level on the displaced turn. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk

lemma BranchStrip.z_ne_zero {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (w : ℂ)
    (hw : w ∈ branchStripInterior S) : S.z j w ≠ 0 := by
  have he := S.level_residual ht j w hw
  intro hz
  rw [cayleyLevelResidual,hz,levelPolynomialEval_zero,cayleyTracePolynomial_constant] at he
  simp only [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_C,
    Polynomial.eval_X,zero_mul,zero_pow f.q_pos.ne',mul_zero,sub_zero] at he
  have hE : complexMomentum w ≠ 0 := Complex.exp_ne_zero _
  exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hE) he

lemma BranchStrip.complex_level {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (w : ℂ)
    (hw : w ∈ branchStripInterior S) (him : w.im ≠ 0) :
    D f (complexRapidity w) (S.z j w) = (4*x:ℂ) := by
  have hZ := S.z_ne_zero ht j w hw
  have hn := complexMomentum_nonstops w him
  have hden : 1-complexMomentum w^2 ≠ 0 := by
    rw [show 1-complexMomentum w^2 = (1-complexMomentum w)*(1+complexMomentum w) by ring]
    apply mul_ne_zero (sub_ne_zero.mpr hn.1.symm)
    intro he
    apply hn.2
    linear_combination he
  have hscale : (S.z j w*(1-complexMomentum w^2))^f.q ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hZ hden)
  have he := S.level_residual ht j w hw
  rw [cayleyLevelResidual,cayleyTracePolynomial_eval f _ _ hn.1 hn.2 hZ] at he
  apply mul_left_cancel₀ hscale
  change (S.z j w*(1-complexMomentum w^2))^f.q*D f (control (complexMomentum w)) (S.z j w) = _
  linear_combination he

end HarperSquare.ProveWalk
