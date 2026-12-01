import HarperSquare.ProveWalk.RegularFixedGerms

/-! Proposition 7.3 Step 1: retain the analytic initial
coordinates of the same regular fixed-germ construction. They identify
its prescribed Cayley sign after meromorphic complete-flow extension. -/
set_option autoImplicit false
noncomputable section
open scoped Topology ComplexConjugate
open Set Filter
namespace HarperSquare.ProveWalk

lemma regular_fixed_analytic_level_germ (f : Flux) (x : ℝ) (p : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hlevel : D f p.1 p.2 = (4*x:ℂ))
    (hθ : Dtheta f p.1 p.2 ≠ 0) (hpi : p.1 ≠ -Complex.I)
    (hpdisk : ‖layerMultiplier p.1‖ < 1) (hfix : Preprint.complexReflection f p = p) :
    ∃ germ : Preprint.LevelGerm f x, Preprint.FixedGerm germ ∧ germ.u 0 = p.1 ∧ germ.z 0 = p.2 ∧
      AnalyticAt ℂ germ.u 0 ∧ AnalyticAt ℂ germ.z 0 := by
  obtain ⟨germ,hu0,hz0,hua,hza⟩ := regular_level_germ f x p hp hlevel hθ
  let γ : ℂ → TimePair := fun t => (germ.u t,germ.z t)
  have hγa : AnalyticAt ℂ γ 0 := hua.prod hza
  have hγ0 : γ 0 = p := Prod.ext hu0 hz0
  have hγunit : (γ 0).1 ≠ 0 ∧ (γ 0).2 ≠ 0 := by rw [hγ0]; exact hp
  have hγd : ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt γ (Preprint.flowVelocity f (γ t)) t :=
    analytic_level_germ_equation germ hua hza (by rw [hu0]; exact hp.1) (by rw [hz0]; exact hp.2)
  have hγfix : Preprint.complexReflection f (γ 0) = γ 0 := by rw [hγ0]; exact hfix
  have hreflection := reflected_solution_germ f γ hγa hγunit hγd hγfix
  let w : ℂ → ℂ := fun t => layerMultiplier (germ.u t)
  have hden : germ.u 0+Complex.I ≠ 0 := by
    rw [hu0]
    intro he
    apply hpi
    linear_combination he
  have hwa : AnalyticAt ℂ w 0 := (hua.sub analyticAt_const).div (hua.add analyticAt_const) hden
  refine ⟨germ,⟨w,hwa,?_,Filter.Eventually.of_forall (fun _ => rfl),hreflection⟩,hu0,hz0,hua,hza⟩
  change ‖layerMultiplier (germ.u 0)‖ < 1
  rw [hu0]
  exact hpdisk

end HarperSquare.ProveWalk
