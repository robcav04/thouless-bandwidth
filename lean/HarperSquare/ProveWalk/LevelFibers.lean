import HarperSquare.ProveWalk.LevelPencil

/-! Proposition 6.5, Step 2: after elimination, every nonzero
level has a nonzero polynomial in z over each nonzero u. At u=±i the
cleared trace vanishes by its first cut factor, leaving the level monomial. -/
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
namespace HarperSquare.ProveWalk

lemma ringMatrix₂Product_first_zero {R : Type*} [Semiring R]
    (A : ℕ → Mat₂ R) (hA : A 0 = 0) (n : ℕ) : ringMatrix₂Product A (n+1) = 0 := by
  induction n with
  | zero => simp [ringMatrix₂Product,hA]
  | succ n ih => rw [ringMatrix₂Product,ih,mul_zero]

lemma clearedTracePolynomial_at_cut (f : Flux) (u : ℂ) (hu : u^2+1 = 0) :
    (clearedTracePolynomial f).map (Polynomial.evalRingHom u) = 0 := by
  let φ := Polynomial.mapRingHom (Polynomial.evalRingHom u)
  have hcu : (C u:Polynomial ℂ)^2+1 = 0 := by
    rw [← C_pow,← C_1,← C_add,hu,C_0]
  have hfirst : (levelPolynomialStep f 0).map φ = 0 := by
    ext i k : 1
    fin_cases i <;> fin_cases k <;> simp [φ,levelPolynomialStep,hcu]
  have hm := ringMatrix₂Product_map φ (levelPolynomialStep f) f.q
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero f.q_pos.ne'
  rw [hn,ringMatrix₂Product_first_zero (fun j => (levelPolynomialStep f j).map φ) hfirst] at hm
  have ht := congrArg Matrix.trace hm
  simpa only [clearedTracePolynomial,hn,Matrix.trace_fin_two,Matrix.map_apply,
    map_add,Matrix.zero_apply,zero_add,φ,Polynomial.coe_mapRingHom,Polynomial.map_add] using ht

lemma clearedLevelPolynomial_fiber_ne_zero (f : Flux) (x u : ℂ)
    (hx : x ≠ 0) (hu : u ≠ 0) :
    (clearedLevelPolynomial f x).map (Polynomial.evalRingHom u) ≠ 0 := by
  by_cases hcut : u^2+1 = 0
  · have hp := clearedTracePolynomial_at_cut f u hcut
    simp only [clearedLevelPolynomial,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X] 
    rw [hp]
    simp only [Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,zero_sub,neg_ne_zero]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hx)
      (mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hu)))
        (pow_ne_zero _ Polynomial.X_ne_zero))
  · have hconst : ((clearedTracePolynomial f).map (Polynomial.evalRingHom u)).coeff 0 =
        (u^2+1)^f.q := by
      rw [Polynomial.coeff_map,clearedTracePolynomial_constant]
      simp
    have hslope : ((C (C x)*(C (4*X^f.q)*X^f.q) : LevelPolynomialRing).map
        (Polynomial.evalRingHom u)).coeff 0 = 0 := by
      simp [ne_of_lt f.q_pos]
    intro he
    have hh := congrArg (fun P : Polynomial ℂ => P.coeff 0) he
    rw [clearedLevelPolynomial,Polynomial.map_sub,Polynomial.coeff_sub,hconst,hslope,
      sub_zero,Polynomial.coeff_zero] at hh
    exact pow_ne_zero _ hcut hh

/-- The actual level curve meets any fixed nonzero algebraic exceptional
set in finitely many torus points, outside finitely many levels. -/
lemma actual_generic_level_finite (f : Flux) (R : LevelPolynomialRing) (hR : R ≠ 0) :
    ∃ S : Finset ℂ, ∀ x ∉ S, x ≠ 0 → Set.Finite
      {p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ D f p.1 p.2 = 4*x ∧
        levelPolynomialEval p.1 p.2 R = 0} := by
  obtain ⟨S,hS⟩ := actual_generic_level_certificate f R hR
  refine ⟨S,?_⟩
  intro x hx hx0
  obtain ⟨A,B,d,hd,hcert⟩ := hS x hx
  have hfinite := finite_common_zeros_of_certificate R (clearedLevelPolynomial f x)
    A B d hd hcert
  apply hfinite.subset
  intro p hp
  refine ⟨hp.2.2.2,?_,clearedLevelPolynomial_fiber_ne_zero f x p.1 hx0 hp.1⟩
  change levelPolynomialEval p.1 p.2 (clearedLevelPolynomial f x) = 0
  rw [clearedLevelPolynomial_eval f x p.1 p.2 hp.1 hp.2.1,hp.2.2.1,sub_self,mul_zero]

end HarperSquare.ProveWalk
