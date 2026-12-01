import HarperSquare.ProveWalk.AffineLevelPolynomial
import HarperSquare.Clock
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Proposition 7.3 Step 1: at u=1 (k=pi/2), the
cleared level polynomial is a nonzero scalar times the simple physical
tick polynomial. Its full degree 2q witnesses a nonzero discriminant. -/
set_option autoImplicit false
noncomputable section
open Polynomial Set
namespace HarperSquare.ProveWalk

lemma physical_tick_separable (f : Flux) (k t : ℝ) (hk : Real.sin k ≠ 0) (ht : |t| < 4) :
    (tiedTick f k t).charpoly.Separable := by
  let P := (tiedTick f k t).charpoly
  have hdeg : P.natDegree = 2*f.q := by
    simp only [P,Matrix.charpoly_natDegree_eq_dim,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  have hcard : P.roots.toFinset.card = 2*f.q := (prop6a_simple f k t hk ht).1
  have hroots : P.roots.card = 2*f.q := le_antisymm (P.card_roots'.trans_eq hdeg)
    (hcard ▸ P.roots.toFinset_card_le)
  apply (Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero (IsAlgClosed.splits _)).mp
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp (hcard.trans hroots.symm)

lemma rapidity_pi_half : rapidity (Real.pi/2) = 1 := by
  unfold rapidity
  rw [show Real.pi/2/2 = Real.pi/4 by ring,Real.cos_pi_div_four,Real.sin_pi_div_four]
  exact div_self (div_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) (by norm_num))

lemma affineLevelPolynomial_at_one (f : Flux) (x : ℝ) (hx : |x| < 1) :
    (affineLevelPolynomial f x).map (Polynomial.evalRingHom (1:ℂ)) =
      C ((2:ℂ)^f.q)*(tiedTick f (Real.pi/2) (4*x)).charpoly := by
  have hk : Real.sin (Real.pi/2) ≠ 0 := by rw [Real.sin_pi_div_two]; norm_num
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.diff (Set.finite_singleton (0:ℂ))).mono
  intro z hz
  have hzn : z ≠ 0 := hz.2
  have he := prop7_tied_tick_polynomial f (Real.pi/2) (4*x) hk ht z hzn
  rw [rapidity_pi_half] at he
  have hP : ((affineLevelPolynomial f x).map (Polynomial.evalRingHom (1:ℂ))).eval z =
      z^f.q*(D f 1 z-(4*x:ℂ)) := by
    have hh := affineLevelPolynomial_eval f x 1 z (by norm_num) hzn
    simpa only [levelPolynomialEval,RingHom.comp_apply,one_mul] using! hh
  change ((affineLevelPolynomial f x).map (Polynomial.evalRingHom (1:ℂ))).eval z =
    (C ((2:ℂ)^f.q)*(tiedTick f (Real.pi/2) (4*x)).charpoly).eval z
  rw [hP,eval_mul,eval_C,he]
  norm_num [r]
  push_cast
  rw [div_pow]
  field_simp

lemma affineLevelPolynomial_at_one_degree (f : Flux) (x : ℝ) (hx : |x| < 1) :
    ((affineLevelPolynomial f x).map (Polynomial.evalRingHom (1:ℂ))).natDegree = 2*f.q := by
  rw [affineLevelPolynomial_at_one f x hx,Polynomial.natDegree_C_mul (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))]
  simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]

lemma affineLevelPolynomial_at_one_separable (f : Flux) (x : ℝ) (hx : |x| < 1) :
    ((affineLevelPolynomial f x).map (Polynomial.evalRingHom (1:ℂ))).Separable := by
  rw [affineLevelPolynomial_at_one f x hx]
  have hk : Real.sin (Real.pi/2) ≠ 0 := by rw [Real.sin_pi_div_two]; norm_num
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  apply Polynomial.Separable.unit_mul
  · exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0)))
  · exact physical_tick_separable f (Real.pi/2) (4*x) hk ht

end HarperSquare.ProveWalk
