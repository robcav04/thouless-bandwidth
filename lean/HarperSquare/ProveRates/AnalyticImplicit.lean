import HarperSquare.Core
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Compactness.Compact

/-! Proposition 8.1, Step 3: analytic implicit functions with complex
parameters. This is the analytic inverse/implicit-function argument, with
the angle included among the parameters. -/
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.Preprint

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

lemma complex_implicit_function_analytic (φ : ImplicitFunctionData ℂ E F G)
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
    have h := complex_implicit_function_analytic φ ha analyticAt_fst
    exact analyticAt_snd.comp h
  exact ⟨g,hinit,han,hd.eventually_apply_implicitFunctionOfProdDomain hi,
    hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi⟩

lemma complex_analytic_simple_root (f : E × ℂ → ℂ) (x : E) (z d : ℂ)
    (ha : AnalyticAt ℂ f (x,z)) (hz : f (x,z) = 0)
    (hd : HasDerivAt (fun w : ℂ => f (x,w)) d z) (hd0 : d ≠ 0) :
    ∃ g : E → ℂ, g x = z ∧ AnalyticAt ℂ g x ∧
      (∀ᶠ y in 𝓝 x, f (y,g y) = 0) ∧
      ∀ᶠ v in 𝓝 (x,z), f v = 0 ↔ g v.1 = v.2 := by
  let i : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd0)
  have hp := ha.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right x z)
  have he : fderiv ℂ f (x,z) ∘L ContinuousLinearMap.inr ℂ E ℂ = (i : ℂ →L[ℂ] ℂ) := by
    rw [hp.unique hd.hasFDerivAt]
    ext w
    rfl
  have hi : (fderiv ℂ f (x,z) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    rw [he]
    exact ContinuousLinearMap.isInvertible_equiv
  obtain ⟨g,hg,hga,hge,hgu⟩ := complex_analytic_implicit_prod f (x,z) ha hi
  exact ⟨g,hg,hga,by simpa only [hz] using hge,by simpa only [hz] using hgu⟩

lemma ordered_parameter_analytic (A : E → ℕ → Mat₂ ℂ) (a : E)
    (hA : ∀ n i j, AnalyticAt ℂ (fun z => A z n i j) a) (n : ℕ) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => ordered (A z) n i j) a := by
  induction n generalizing i j with
  | zero => exact analyticAt_const
  | succ n ih =>
    change AnalyticAt ℂ (fun z => ∑ k : Fin 2, A z n i k*ordered (A z) n k j) a
    exact Finset.analyticAt_fun_sum _ (fun k _ => (hA n i k).mul (ih k j))

lemma compact_uniform_near_zero {V : Type*} [NormedAddCommGroup V]
    (K : Set ℝ) (hK : IsCompact K) (P : V → ℝ → Prop)
    (hP : ∀ a ∈ K, ∀ᶠ p : V × ℝ in 𝓝 (0,a), P p.1 p.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ K, ∀ v : V, ‖v‖ < r → P v a := by
  -- Proposition 8.1, Step 3: compactness of the angle circle makes
  -- a neighborhood of the zero section uniform in the angle.
  have hu := hK.eventually_forall_of_forall_eventually hP
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hu
  exact ⟨r,hr,fun a ha v hv => hball (by simpa only [dist_zero_right] using hv) a ha⟩

lemma compact_root_uniqueness (F : ℂ → ℝ → ℂ) (K : Set ℝ) (hK : IsCompact K)
    (hlocal : ∀ a ∈ K, ∃ g : ℂ × ℝ → ℂ,
      ∀ᶠ p : (ℂ × ℝ) × ℂ in 𝓝 ((0,a),0),
        F p.2 p.1.2 = p.1.1 ↔ g p.1 = p.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ K, ∀ x c d : ℂ,
      ‖x‖ < r → ‖c‖ < r → ‖d‖ < r → F c a = x → F d a = x → c = d := by
  let P : (ℂ × ℂ × ℂ) → ℝ → Prop := fun p a =>
    F p.2.1 a = p.1 → F p.2.2 a = p.1 → p.2.1 = p.2.2
  have hP (a : ℝ) (ha : a ∈ K) :
      ∀ᶠ p : (ℂ × ℂ × ℂ) × ℝ in 𝓝 ((0,0,0),a), P p.1 p.2 := by
    obtain ⟨g,hg⟩ := hlocal a ha
    have hm₁ : Tendsto (fun p : (ℂ × ℂ × ℂ) × ℝ => ((p.1.1,p.2),p.1.2.1))
        (𝓝 ((0,0,0),a)) (𝓝 ((0,a),0)) :=
      (show Continuous (fun p : (ℂ × ℂ × ℂ) × ℝ => ((p.1.1,p.2),p.1.2.1)) from by fun_prop).continuousAt.tendsto
    have hm₂ : Tendsto (fun p : (ℂ × ℂ × ℂ) × ℝ => ((p.1.1,p.2),p.1.2.2))
        (𝓝 ((0,0,0),a)) (𝓝 ((0,a),0)) :=
      (show Continuous (fun p : (ℂ × ℂ × ℂ) × ℝ => ((p.1.1,p.2),p.1.2.2)) from by fun_prop).continuousAt.tendsto
    filter_upwards [hm₁.eventually hg, hm₂.eventually hg] with p h₁ h₂
    exact fun hc hd => (h₁.mp hc).symm.trans (h₂.mp hd)
  obtain ⟨r,hr,hru⟩ := compact_uniform_near_zero K hK P hP
  refine ⟨r,hr,fun a ha x c d hx hc hd => ?_⟩
  apply hru a ha (x,c,d)
  simpa only [Prod.norm_def, max_lt_iff] using And.intro hx (And.intro hc hd)

end HarperSquare.Preprint
