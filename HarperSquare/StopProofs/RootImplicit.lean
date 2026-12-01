import HarperSquare.StopProofs.AnalyticImplicit
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.StopProofs

lemma analytic_simple_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : E × ℂ → ℂ) (x : E) (z d : ℂ)
    (ha : AnalyticAt ℝ F (x,z)) (hz : F (x,z)=0)
    (hd : HasDerivAt (fun w : ℂ => F (x,w)) d z) (hd0 : d≠0) :
    ∃ g : E → ℂ, g x=z ∧ AnalyticAt ℝ g x ∧
      (∀ᶠ y in 𝓝 x, F (y,g y)=0) ∧
      ∀ᶠ v in 𝓝 (x,z), F v=0 ↔ g v.1=v.2 := by
  let i : ℂ ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd0)).restrictScalars ℝ
  have hp := ha.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right x z)
  have heq : fderiv ℝ F (x,z) ∘L ContinuousLinearMap.inr ℝ E ℂ = (i : ℂ →L[ℝ] ℂ) := by
    have h := hp.unique (hd.hasFDerivAt.restrictScalars ℝ)
    rw [h]
    ext w
    rfl
  have hi : (fderiv ℝ F (x,z) ∘L ContinuousLinearMap.inr ℝ E ℂ).IsInvertible := by
    rw [heq]
    exact ContinuousLinearMap.isInvertible_equiv
  obtain ⟨g,hg,hga,hge,hgu⟩ := analytic_implicit_prod F (x,z) ha hi
  exact ⟨g,hg,hga,by simpa only [hz] using hge,by simpa only [hz] using hgu⟩

lemma analytic_simple_real_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : E × ℝ → ℝ) (x : E) (z d : ℝ)
    (ha : AnalyticAt ℝ F (x,z)) (hz : F (x,z)=0)
    (hd : HasDerivAt (fun w : ℝ => F (x,w)) d z) (hd0 : d≠0) :
    ∃ g : E → ℝ, g x=z ∧ AnalyticAt ℝ g x ∧
      (∀ᶠ y in 𝓝 x, F (y,g y)=0) ∧
      ∀ᶠ v in 𝓝 (x,z), F v=0 ↔ g v.1=v.2 := by
  let i : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd0)
  have hp := ha.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right x z)
  have heq : fderiv ℝ F (x,z) ∘L ContinuousLinearMap.inr ℝ E ℝ=(i : ℝ →L[ℝ] ℝ) := by
    rw [hp.unique hd.hasFDerivAt]
    ext w
    rfl
  have hi : (fderiv ℝ F (x,z) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    rw [heq]
    exact ContinuousLinearMap.isInvertible_equiv
  obtain ⟨g,hg,hga,hge,hgu⟩ := analytic_implicit_prod F (x,z) ha hi
  exact ⟨g,hg,hga,by simpa only [hz] using hge,by simpa only [hz] using hgu⟩

lemma simple_transverse_zero (F : ℝ × ℝ → ℝ) (t d : ℝ)
    (ha : AnalyticAt ℝ F (0,t)) (hd : HasDerivAt (fun k => F (k,t)) d 0) (hd0 : d≠0)
    (hline : ∀ᶠ v in 𝓝 t, F (0,v)=0) :
    ∀ᶠ kt in 𝓝 ((0:ℝ),t), F kt=0 → kt.1=0 := by
  let H : ℝ × ℝ → ℝ := fun vk => F (vk.2,vk.1)
  have hH : AnalyticAt ℝ H (t,0) := ha.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
  have hH0 : H (t,0)=0 := hline.self_of_nhds
  obtain ⟨g,hg,hga,hgr,hgu⟩ := analytic_simple_real_root H t 0 d hH hH0 hd hd0
  have hg0 : ∀ᶠ v in 𝓝 t, g v=0 := by
    have hm : Tendsto (fun v : ℝ => (v,(0:ℝ))) (𝓝 t) (𝓝 (t,(0:ℝ))) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [hm.eventually hgu,hline] with v hu hv
    exact hu.mp hv
  have hm : Tendsto (fun kt : ℝ × ℝ => (kt.2,kt.1)) (𝓝 ((0:ℝ),t)) (𝓝 (t,(0:ℝ))) :=
    (continuousAt_snd.prodMk continuousAt_fst).tendsto
  have ht : Tendsto (fun kt : ℝ × ℝ => kt.2) (𝓝 ((0:ℝ),t)) (𝓝 t) := continuousAt_snd.tendsto
  filter_upwards [hm.eventually hgu,ht.eventually hg0] with kt hu hg0 hzero
  exact (hu.mp hzero).symm.trans hg0

end HarperSquare.StopProofs
