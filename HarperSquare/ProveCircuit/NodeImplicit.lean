import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveCircuit

/-! The complex analytic implicit-function step used in Proposition 6.2
for the simple roots of each square-free factor. -/
variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

lemma complex_analytic_inverse (f : E → F) (a : E) (i : E ≃L[ℂ] F)
    (ha : AnalyticAt ℂ f a) (hd : HasStrictFDerivAt f (i : E →L[ℂ] F) a) :
    AnalyticAt ℂ (hd.toOpenPartialHomeomorph f).symm (f a) := by
  obtain ⟨p,hp⟩ := ha
  have hp1 : p 1 = (continuousMultilinearCurryFin1 ℂ E F).symm i := by
    apply (continuousMultilinearCurryFin1 ℂ E F).injective
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hp.hasFDerivAt.unique hd.hasFDerivAt
  exact ((hd.toOpenPartialHomeomorph f).hasFPowerSeriesAt_symm
    hd.mem_toOpenPartialHomeomorph_source hp hp1).analyticAt

lemma complex_implicit_analytic (φ : ImplicitFunctionData ℂ E F G)
    (hl : AnalyticAt ℂ φ.leftFun φ.pt) (hr : AnalyticAt ℂ φ.rightFun φ.pt) :
    AnalyticAt ℂ (φ.implicitFunction (φ.leftFun φ.pt)) (φ.rightFun φ.pt) := by
  let i := φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv φ.range_leftDeriv
    φ.range_rightDeriv φ.isCompl_ker
  have ha : AnalyticAt ℂ φ.prodFun φ.pt := hl.prod hr
  have hd : HasStrictFDerivAt φ.prodFun (i : E →L[ℂ] F × G) φ.pt := φ.hasStrictFDerivAt
  have hi := complex_analytic_inverse φ.prodFun φ.pt i ha hd
  have hm : AnalyticAt ℂ (fun y : G => (φ.leftFun φ.pt,y)) (φ.rightFun φ.pt) :=
    analyticAt_const.prod analyticAt_id
  exact hi.comp_of_eq hm rfl

lemma complex_analytic_implicit_prod (f : E × G → H) (u : E × G)
    (ha : AnalyticAt ℂ f u)
    (hi : (fderiv ℂ f u ∘L ContinuousLinearMap.inr ℂ E G).IsInvertible) :
    ∃ g : E → G, g u.1 = u.2 ∧ AnalyticAt ℂ g u.1 ∧
      (∀ᶠ x in 𝓝 u.1, f (x,g x) = f u) ∧
      ∀ᶠ v in 𝓝 u, f v = f u ↔ g v.1 = v.2 := by
  let hd := ha.hasStrictFDerivAt
  let φ := hd.implicitFunctionDataOfProdDomain hi
  let g := hd.implicitFunctionOfProdDomain hi
  have hinit : g u.1 = u.2 :=
    (hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi).self_of_nhds.mp rfl
  have han : AnalyticAt ℂ g u.1 := by
    have h := complex_implicit_analytic φ ha analyticAt_fst
    exact analyticAt_snd.comp h
  exact ⟨g,hinit,han,hd.eventually_apply_implicitFunctionOfProdDomain hi,
    hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi⟩

lemma complex_analytic_simple_root (F : E × ℂ → ℂ) (x : E) (z d : ℂ)
    (ha : AnalyticAt ℂ F (x,z)) (hz : F (x,z) = 0)
    (hd : HasDerivAt (fun w : ℂ => F (x,w)) d z) (hd0 : d ≠ 0) :
    ∃ g : E → ℂ, g x = z ∧ AnalyticAt ℂ g x ∧
      (∀ᶠ y in 𝓝 x, F (y,g y) = 0) ∧
      ∀ᶠ v in 𝓝 (x,z), F v = 0 ↔ g v.1 = v.2 := by
  let i : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd0)
  have hp := ha.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right x z)
  have heq : fderiv ℂ F (x,z) ∘L ContinuousLinearMap.inr ℂ E ℂ = (i : ℂ →L[ℂ] ℂ) := by
    rw [hp.unique hd.hasFDerivAt]
    ext w
    rfl
  have hi : (fderiv ℂ F (x,z) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    rw [heq]
    exact ContinuousLinearMap.isInvertible_equiv
  obtain ⟨g,hg,hga,hge,hgu⟩ := complex_analytic_implicit_prod F (x,z) ha hi
  exact ⟨g,hg,hga,by simpa only [hz] using hge,by simpa only [hz] using hgu⟩

end HarperSquare.ProveCircuit

