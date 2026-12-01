import HarperSquare.PoissonSteps.AreaParametrisation
import HarperSquare.Examples
import HarperSquare.ProveWalk.FlowAnalytic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Example 7.4: convert the printed four real coordinate derivatives
and area coefficient into the pair Hamilton equation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology
namespace HarperSquare.PoissonSteps
open Preprint ProveWalk

theorem unit_angular_derivative (Z : ℝ → ℂ) (t : ℝ)
    (hZ : DifferentiableAt ℝ Z t) (hu : ∀ᶠ s in 𝓝 t, ‖Z s‖=1) :
    deriv Z t/(Complex.I*Z t)=((deriv Z t/(Complex.I*Z t)).re:ℂ) := by
  have hn := hZ.hasDerivAt.norm_sq
  have he : (fun s => ‖Z s‖^2)=ᶠ[𝓝 t] (fun _ => (1:ℝ)) :=
    hu.mono (by intro s hs; change ‖Z s‖^2=1; rw [hs]; norm_num)
  have hd := (hn.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t (1:ℝ))
  have hz := hu.self_of_nhds
  have him : (deriv Z t/(Complex.I*Z t)).im=0 := by
    rw [div_eq_mul_inv,mul_inv_rev,Complex.inv_eq_conj hz,Complex.inv_I]
    simp only [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
    rw [real_inner_eq_re_inner,RCLike.inner_apply'] at hd
    change 2*(star (Z t)*deriv Z t).re=0 at hd
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im] at hd
    nlinarith
  exact Complex.ext (by simp) (by simpa using him)

theorem circle_area_coefficient (A : ℝ → ℝ → ℝ) (Z : ℝ → ℝ → ℂ)
    (x a : ℝ) (hA : 0<A x a)
    (hAx : DifferentiableAt ℝ (fun t => A t a) x)
    (hAa : DifferentiableAt ℝ (A x) a)
    (hZx : DifferentiableAt ℝ (fun t => Z t a) x)
    (hZa : DifferentiableAt ℝ (Z x) a)
    (hunitx : ∀ᶠ t in 𝓝 x, ‖Z t a‖=1)
    (hunita : ∀ᶠ t in 𝓝 a, ‖Z x t‖=1) :
    elapsedArea halfFlux (Complex.I*A x a,Z x a)
      (deriv (fun t => Complex.I*(A t a:ℂ)) x,deriv (fun t => Z t a) x)
      (deriv (fun t => Complex.I*(A x t:ℂ)) a,deriv (Z x) a) =
    ((-2*(deriv (fun t => Real.log (A t a)) x *
      (deriv (Z x) a/(Complex.I*Z x a)).re -
      deriv (fun t => Real.log (A x t)) a *
      (deriv (fun t => Z t a) x/(Complex.I*Z x a)).re):ℝ):ℂ) := by
  have hdx := ((hAx.hasDerivAt.ofReal_comp).const_mul Complex.I).deriv
  have hda := ((hAa.hasDerivAt.ofReal_comp).const_mul Complex.I).deriv
  have hlx := (hAx.hasDerivAt.log hA.ne').deriv
  have hla := (hAa.hasDerivAt.log hA.ne').deriv
  have hzx := unit_angular_derivative (fun t => Z t a) x hZx hunitx
  have hza := unit_angular_derivative (Z x) a hZa hunita
  have hzn : Z x a≠0 := by
    intro he; have h := hunita.self_of_nhds; rw [he,norm_zero] at h; norm_num at h
  rw [hdx,hda,hlx,hla]
  have hzx' : deriv (fun t => Z t a) x =
      ((deriv (fun t => Z t a) x/(Complex.I*Z x a)).re:ℂ)*(Complex.I*Z x a) :=
    (div_eq_iff (mul_ne_zero Complex.I_ne_zero hzn)).mp hzx
  have hza' : deriv (Z x) a = ((deriv (Z x) a/(Complex.I*Z x a)).re:ℂ)*(Complex.I*Z x a) :=
    (div_eq_iff (mul_ne_zero Complex.I_ne_zero hzn)).mp hza
  unfold elapsedArea
  simp only [halfFlux,Nat.cast_ofNat,Prod.fst,Prod.snd]
  conv_lhs => rw [hzx',hza']
  push_cast
  field_simp [hA.ne',Complex.ofReal_ne_zero.mpr hA.ne',hzn,Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem orbit_reparametrization (f : Flux) (x : ℝ) (Γ : CompleteLevelOrbit f x)
    (hreg : ∀ v : ℝ, Γ.u v≠0 ∧ Γ.z v≠0 ∧ AnalyticAt ℂ Γ.u v ∧ AnalyticAt ℂ Γ.z v)
    (T r : ℝ → ℝ) (hT : ∀ a, HasDerivAt T (r a) a) (hr : Continuous r)
    (Q : ℝ → TimePair) (hQ : ∀ a, HasDerivAt Q ((r a:ℂ) • flowVelocity f (Q a)) a)
    (hinit : (Γ.u (T 0),Γ.z (T 0))=Q 0) :
    ∀ a : ℝ, (Γ.u (T a),Γ.z (T a))=Q a := by
  let F : ℝ → TimePair := fun a => (Γ.u (T a),Γ.z (T a))
  have hF : ∀ a, HasDerivAt F ((r a:ℂ) • flowVelocity f (F a)) a := by
    intro a
    have h := hreg (T a)
    have hd := Γ.equation (T a) h.1 h.2.1 h.2.2.1 h.2.2.2
    have hu := hd.2.1.comp_ofReal.scomp a (hT a)
    have hz := hd.2.2.comp_ofReal.scomp a (hT a)
    convert! hu.prodMk hz using 1 <;> simp [F,smul_eq_mul,mul_comm]
  have hV : ∀ a, AnalyticAt ℂ (flowVelocity f) (F a) := fun a =>
    flowVelocity_analytic f (F a) ⟨(hreg (T a)).1,(hreg (T a)).2.1⟩
  have he := real_rate_unique (flowVelocity f) (fun a => (r a:ℂ)) F Q
    (Complex.continuous_ofReal.comp hr) hF hQ hV hinit
  intro a
  exact congrFun he a

end HarperSquare.PoissonSteps
