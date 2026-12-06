import HarperSquare.ProveEdges.EnergyBoundaryInterior

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Complex Set Filter
namespace HarperSquare.ProveEdges

/-- Local branch away from the band tips, as used on the straight
pieces of the indented contour in 9.2, Steps 2a–2b. -/
lemma energyBoundaryRoot_regular_germ (f : Flux) (E : ℝ)
    (hE : |(P f).eval E/4| ≠ 1) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A (E:ℂ) ∧ A (E:ℂ) = energyBoundaryRoot f E ∧
      energyBoundaryRoot f =ᶠ[𝓝[{w : ℂ | 0 ≤ w.im}] (E:ℂ)] A := by
  rcases lt_or_gt_of_ne hE with hi | ho
  · exact energyBoundaryRoot_interior_germ f E hi
  · have hext : energyLevel f E ∈ exteriorComplex := by
      right
      rwa [energyLevel_real, Complex.ofReal_re]
    refine ⟨fun w => bandRoot (energyLevel f w),
      (bandRoot_analytic _ hext).comp (energyLevel_analytic f E), ?_, ?_⟩
    · simp [energyBoundaryRoot, not_lt.mpr ho.le]
    · have hh : ∀ᶠ w : ℂ in 𝓝 (E:ℂ), 1 < |(P f).eval w.re/4| := by
        exact (show Continuous (fun w : ℂ => |(P f).eval w.re/4|) by fun_prop
          ).continuousAt.eventually_const_lt ho
      filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with w hw
      simp [energyBoundaryRoot, not_lt.mpr hw.le]

lemma energyBoundaryRoot_regular_continuous (f : Flux) (E : ℝ)
    (hE : |(P f).eval E/4| ≠ 1) :
    ContinuousWithinAt (energyBoundaryRoot f) {w : ℂ | 0 ≤ w.im} (E:ℂ) := by
  obtain ⟨A, hA, hv, he⟩ := energyBoundaryRoot_regular_germ f E hE
  exact hA.continuousAt.continuousWithinAt.congr_of_eventuallyEq he hv.symm

lemma boundaryEnergyIntegrand_regular_continuous (f : Flux) (x E : ℝ)
    (htip : |(P f).eval E/4| ≠ 1) (hpole : (P f).eval E/4 ≠ x) :
    ContinuousWithinAt (boundaryEnergyIntegrand f x) {w : ℂ | 0 ≤ w.im} (E:ℂ) := by
  have hlevel : energyLevel f E-(x:ℂ) ≠ 0 := by
    rw [energyLevel_real, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact sub_ne_zero.mpr hpole
  have hroot : energyBoundaryRoot f E ≠ 0 := by
    intro hz
    have hh := energyBoundaryRoot_sq f (E:ℂ) (by simp)
    rw [hz, zero_pow (by decide : (2:ℕ) ≠ 0), energyLevel_real,
      ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub] at hh
    have hh' : ((P f).eval E/4)^2-1 = 0 := Complex.ofReal_eq_zero.mp hh.symm
    apply htip
    have hs : ((P f).eval E/4)^2 = 1 := by linarith
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rwa [sq_abs, one_pow])
  exact ((energyLevel_analytic f E).continuousAt.continuousWithinAt.sub
    continuousWithinAt_const |>.mul (energyBoundaryRoot_regular_continuous f E htip)
    ).inv₀ (mul_ne_zero hlevel hroot)

end HarperSquare.ProveEdges
