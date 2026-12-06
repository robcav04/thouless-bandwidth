import HarperSquare.ProveWalk.FreeSquareFlow

/-! Proposition 6.5, Steps 1--2: analytic local dual-time
forms on every moving one-site image chart. Choose either nonzero
velocity coordinate and shrink the chart before dividing by it. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

def freeAffineVelocity (p : TimePair) : TimePair :=
  (Complex.I/4*(p.1^2+1)*(p.2-p.2⁻¹),-Complex.I/4*(p.2^2+1)*(p.1-p.1⁻¹))

lemma freeAffineVelocity_eq (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    Preprint.flowVelocity freeFlux p = freeAffineVelocity p := by
  rw [← freeFlux_velocity p hp]
  unfold hamiltonianVelocity
  rw [squareDifferential_snd p hp,squareDifferential_fst p hp]
  apply Prod.ext <;> dsimp only [freeAffineVelocity] <;> unfold hop <;>
    field_simp [hp.1,hp.2] <;> ring

lemma freeFlux_velocity_analytic (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    AnalyticAt ℂ (Preprint.flowVelocity freeFlux) p := by
  have ha : AnalyticAt ℂ (fun s : TimePair => s.1^2+1) p := (analyticAt_fst.pow 2).add analyticAt_const
  have hb : AnalyticAt ℂ (fun s : TimePair => s.2^2+1) p := (analyticAt_snd.pow 2).add analyticAt_const
  have hc : AnalyticAt ℂ (fun s : TimePair => s.2-s.2⁻¹) p := analyticAt_snd.sub (analyticAt_snd.inv hp.2)
  have hd : AnalyticAt ℂ (fun s : TimePair => s.1-s.1⁻¹) p := analyticAt_fst.sub (analyticAt_fst.inv hp.1)
  have hV : AnalyticAt ℂ freeAffineVelocity p :=
    ((analyticAt_const.mul ha).mul hc).prod ((analyticAt_const.mul hb).mul hd)
  apply hV.congr
  filter_upwards [continuous_fst.continuousAt.eventually_ne hp.1,
    continuous_snd.continuousAt.eventually_ne hp.2] with s hs1 hs2
  exact (freeAffineVelocity_eq s ⟨hs1,hs2⟩).symm

lemma analytic_local_dual_time (V : TimePair → TimePair) (p : TimePair)
    (hV : AnalyticAt ℂ V p) (hV0 : V p ≠ 0) :
    ∃ τ : TimePair → (TimePair →L[ℂ] ℂ), AnalyticAt ℂ τ p ∧
      ∀ᶠ s in 𝓝 p, τ s (V s) = 1 := by
  by_cases h1 : (V p).1 = 0
  · have h2 : (V p).2 ≠ 0 := by
      intro he
      apply hV0
      exact Prod.ext h1 he
    let τ : TimePair → (TimePair →L[ℂ] ℂ) := fun s =>
      ((V s).2)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ
    have hv2 : AnalyticAt ℂ (fun s => (V s).2) p := analyticAt_snd.comp hV
    refine ⟨τ,?_,?_⟩
    · exact (hv2.inv h2).smul analyticAt_const
    · filter_upwards [hv2.continuousAt.eventually_ne h2] with s hs
      simp [τ,ContinuousLinearMap.smul_apply,smul_eq_mul,hs]
  · let τ : TimePair → (TimePair →L[ℂ] ℂ) := fun s =>
      ((V s).1)⁻¹ • ContinuousLinearMap.fst ℂ ℂ ℂ
    have hv1 : AnalyticAt ℂ (fun s => (V s).1) p := analyticAt_fst.comp hV
    refine ⟨τ,?_,?_⟩
    · exact (hv1.inv h1).smul analyticAt_const
    · filter_upwards [hv1.continuousAt.eventually_ne h1] with s hs
      simp [τ,ContinuousLinearMap.smul_apply,smul_eq_mul,hs]

end HarperSquare.ProveWalk
