import HarperSquare.ProveWalk.PhysicalLevelSpecialization
import HarperSquare.ProveWalk.FiniteCriticalCoordinates

/-! Proposition 7.3 Step 1: the actual level's
z-discriminant has finitely many critical coordinates away from u=0,
+i,-i. Excluding their z-values makes either fixed-locus tuning regular. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter Polynomial
namespace HarperSquare.ProveWalk

lemma affine_level_critical_derivative (f : Flux) (x : ℝ) (u z : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hlevel : D f u z = (4*x:ℂ)) (hθ : Dtheta f u z = 0) :
    ((affineLevelPolynomial f x).derivative.map (Polynomial.evalRingHom u)).eval z = 0 := by
  have hDz : deriv (D f u) z = 0 := by
    change Complex.I*z*deriv (D f u) z = 0 at hθ
    exact (mul_eq_zero.mp hθ).resolve_left (mul_ne_zero Complex.I_ne_zero hz)
  have he : (fun a : ℂ => ((affineLevelPolynomial f x).map (Polynomial.evalRingHom u)).eval a)
      =ᶠ[𝓝 z] (fun a => (u*a)^f.q*(D f u a-(4*x:ℂ))) := by
    filter_upwards [continuousAt_id.eventually_ne hz] with a ha
    simpa only [levelPolynomialEval,RingHom.comp_apply] using! affineLevelPolynomial_eval f x u a hu ha
  have hpow := ((hasDerivAt_id z).const_mul u).pow f.q
  have hD : HasDerivAt (fun a : ℂ => D f u a-(4*x:ℂ)) 0 z := by
    simpa only [hDz] using (RowProofs.D_analytic f u z hz).differentiableAt.hasDerivAt.sub_const (4*x:ℂ)
  have hR : HasDerivAt (fun a : ℂ => (u*a)^f.q*(D f u a-(4*x:ℂ))) 0 z := by
    simpa only [id_eq,hlevel,sub_self,mul_zero,zero_mul,add_zero] using! hpow.mul hD
  have hP := hR.congr_of_eventuallyEq he
  have hzP := (((affineLevelPolynomial f x).map (Polynomial.evalRingHom u)).hasDerivAt z).unique hP
  rw [← Polynomial.derivative_map]
  exact hzP

lemma finite_level_critical_points (f : Flux) (x : ℝ) (hx : |x| < 1) :
    Set.Finite {p : (ℂ × ℂ) | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1^2+1 ≠ 0 ∧
      D f p.1 p.2 = (4*x:ℂ) ∧ Dtheta f p.1 p.2 = 0} := by
  have hfinite := finite_critical_points_of_simple_specialization (affineLevelPolynomial f x)
    (2*f.q) (Nat.mul_pos (by decide) f.q_pos) (affineLevelPolynomial_degree_le f x) 1
    (affineLevelPolynomial_at_one_degree f x hx) (affineLevelPolynomial_at_one_separable f x hx)
  apply hfinite.subset
  intro p hp
  refine ⟨?_,affine_level_critical_derivative f x p.1 p.2 hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2,
    affineLevelPolynomial_fibre_ne_zero f x p.1 hp.2.2.1⟩
  have he := affineLevelPolynomial_eval f x p.1 p.2 hp.1 hp.2.1
  simpa only [levelPolynomialEval,RingHom.comp_apply,hp.2.2.2.1,sub_self,mul_zero] using! he

lemma exists_finite_critical_z (f : Flux) (x : ℝ) (hx : |x| < 1) :
    ∃ bad : Finset ℂ, ∀ u z : ℂ, u ≠ 0 → z ≠ 0 → u^2+1 ≠ 0 →
      D f u z = (4*x:ℂ) → z ∉ bad → Dtheta f u z ≠ 0 := by
  classical
  let S : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1^2+1 ≠ 0 ∧
    D f p.1 p.2 = (4*x:ℂ) ∧ Dtheta f p.1 p.2 = 0}
  have hS : S.Finite := finite_level_critical_points f x hx
  let bad : Finset ℂ := (hS.image Prod.snd).toFinset
  refine ⟨bad,?_⟩
  intro u z hu hz hU hlevel hbad hθ
  apply hbad
  change z ∈ (hS.image Prod.snd).toFinset
  apply ((hS.image Prod.snd).mem_toFinset).mpr
  exact ⟨(u,z),⟨hu,hz,hU,hlevel,hθ⟩,rfl⟩

end HarperSquare.ProveWalk
