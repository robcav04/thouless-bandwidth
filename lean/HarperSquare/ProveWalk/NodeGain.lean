import HarperSquare.ProveWalk.NodeWrapRoot

/-! Proposition 6.5, Step 2: on each backward-node chart
the nonzero surviving wrap has both locally analytic square-root choices.
These are the local image paths used in finite chart subdivision. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma node_gain_analytic (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : TimePair → ℂ) (hη : AnalyticAt ℂ η p) (hη0 : η p ≠ 0) :
    AnalyticAt ℂ (fun s => Preprint.axialGain f s.1 s.2 (η s)) p := by
  let a : TimePair → ℂ := fun s => s.1*s.2
  let b : TimePair → ℂ := fun s => s.2/s.1
  have ha : AnalyticAt ℂ a p := analyticAt_fst.mul analyticAt_snd
  have hb : AnalyticAt ℂ b p := analyticAt_snd.div analyticAt_fst hp.1
  have ha0 : a p ≠ 0 := mul_ne_zero hp.1 hp.2
  have hb0 : b p ≠ 0 := div_ne_zero hp.2 hp.1
  have hφ : ∀ j, j < f.q → omega f^j ≠ 0 := fun j _ => pow_ne_zero _ (Complex.exp_ne_zero _)
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hd⟩ := Preprint.axial_degrees (fun j => omega f^j)
    f.q f.q_pos hφ (by simp)
  have hQ := (Preprint.clearedAxial_analytic_eval_comp (fun j => omega f^j)
    f.q p a b η ha hb hη ha0 hb0).2
  have hrel : (fun s => Preprint.axialGain f s.1 s.2 (η s)) =ᶠ[𝓝 p]
      (fun s => b s*(Preprint.clearedAxial (fun j => omega f^j) (a s) (b s) f.q).2.eval (η s)/(η s)^(f.q-1)) := by
    filter_upwards [ha.continuousAt.eventually_ne ha0,hb.continuousAt.eventually_ne hb0,
      hη.continuousAt.eventually_ne hη0] with s hsa hsb hsη
    have hh := ((hd (a s) (b s) hsa hsb).2.2.2.2.2.2 (η s) hsη).2
    change _ = (η s)^(f.q-1)/b s*Preprint.axialGain f s.1 s.2 (η s) at hh
    rw [hh]
    field_simp [hsb,hsη]
  exact ((hb.mul hQ).div (hη.pow (f.q-1)) (pow_ne_zero _ hη0)).congr hrel.symm


end HarperSquare.ProveWalk
