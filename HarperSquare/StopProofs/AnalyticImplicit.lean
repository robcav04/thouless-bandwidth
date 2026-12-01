import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.StopProofs

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

lemma analytic_inverse (f : E → F) (a : E) (i : E ≃L[ℝ] F)
    (ha : AnalyticAt ℝ f a) (hd : HasStrictFDerivAt f (i : E →L[ℝ] F) a) :
    AnalyticAt ℝ (hd.toOpenPartialHomeomorph f).symm (f a) := by
  obtain ⟨p,hp⟩ := ha
  have hp1 : p 1=(continuousMultilinearCurryFin1 ℝ E F).symm i := by
    apply (continuousMultilinearCurryFin1 ℝ E F).injective
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hp.hasFDerivAt.unique hd.hasFDerivAt
  exact ((hd.toOpenPartialHomeomorph f).hasFPowerSeriesAt_symm
    hd.mem_toOpenPartialHomeomorph_source hp hp1).analyticAt

lemma implicit_function_analytic (φ : ImplicitFunctionData ℝ E F G)
    (hl : AnalyticAt ℝ φ.leftFun φ.pt) (hr : AnalyticAt ℝ φ.rightFun φ.pt) :
    AnalyticAt ℝ (φ.implicitFunction (φ.leftFun φ.pt)) (φ.rightFun φ.pt) := by
  let i := φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv φ.range_leftDeriv
    φ.range_rightDeriv φ.isCompl_ker
  have ha : AnalyticAt ℝ φ.prodFun φ.pt := hl.prod hr
  have hd : HasStrictFDerivAt φ.prodFun (i : E →L[ℝ] F × G) φ.pt := φ.hasStrictFDerivAt
  have hi := analytic_inverse φ.prodFun φ.pt i ha hd
  have hm : AnalyticAt ℝ (fun y : G => (φ.leftFun φ.pt,y)) (φ.rightFun φ.pt) :=
    analyticAt_const.prod analyticAt_id
  exact hi.comp_of_eq hm rfl

lemma analytic_implicit_prod (f : E × G → H) (u : E × G)
    (ha : AnalyticAt ℝ f u)
    (hi : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ E G).IsInvertible) :
    ∃ g : E → G, g u.1=u.2 ∧ AnalyticAt ℝ g u.1 ∧
      (∀ᶠ x in 𝓝 u.1, f (x,g x)=f u) ∧
      ∀ᶠ v in 𝓝 u, f v=f u ↔ g v.1=v.2 := by
  let hd := ha.hasStrictFDerivAt
  let φ := hd.implicitFunctionDataOfProdDomain hi
  let g := hd.implicitFunctionOfProdDomain hi
  have hinit : g u.1=u.2 :=
    (hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi).self_of_nhds.mp rfl
  have han : AnalyticAt ℝ g u.1 := by
    have h := implicit_function_analytic φ ha analyticAt_fst
    exact analyticAt_snd.comp h
  exact ⟨g,hinit,han,hd.eventually_apply_implicitFunctionOfProdDomain hi,
    hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi⟩

end HarperSquare.StopProofs
