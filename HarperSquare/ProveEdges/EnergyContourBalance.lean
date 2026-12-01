import HarperSquare.ProveEdges.IndentedContour
import HarperSquare.ProveEdges.RealBoundaryValues
import HarperSquare.ProveEdges.TouchResidue
import HarperSquare.ProveEdges.ExteriorDecay

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Complex Set Filter MeasureTheory
namespace HarperSquare.ProveEdges

def energyBoundaryBad (f : Flux) (x : ℝ) : Finset ℝ := by
  classical
  exact levelRoots f x ∪ (levelRoots f (-1) ∪ levelRoots f 1)

lemma mem_energyBoundaryBad (f : Flux) (x E : ℝ) :
    E ∈ energyBoundaryBad f x ↔ (P f).eval E = 4*x ∨
      (P f).eval E = -4 ∨ (P f).eval E = 4 := by
  classical
  simp only [energyBoundaryBad, Finset.mem_union, mem_levelRoots_iff]
  norm_num

def energyBoundaryResidue (f : Flux) (x E : ℝ) : ℂ := by
  classical
  exact if (P f).eval E = 4*x then
    -Complex.I/((|(P f).derivative.eval E|/4:ℝ)*Real.sqrt (1-x^2))
  else if (P f).derivative.eval E = 0 then
    Complex.I/(((1-((P f).eval E/4)*x)*Real.sqrt (|(P f).derivative.derivative.eval E/4|):ℝ):ℂ)
  else 0

lemma boundary_energy_continuous (f : Flux) (x : ℝ) (hx : x ∈ band) :
    ContinuousOn (boundaryEnergyIntegrand f x) (regularUpperBoundary (energyBoundaryBad f x)) := by
  intro w hw
  by_cases hup : 0 < w.im
  · exact (boundaryEnergyIntegrand_analytic_upper f x hx w hup).continuousAt.continuousWithinAt
  · have hi : w.im = 0 := le_antisymm (le_of_not_gt hup) hw.1
    have he : (w.re:ℂ) = w := by apply Complex.ext <;> simp [hi]
    have hnot := hw.2 hi
    have hpole : (P f).eval w.re/4 ≠ x := by
      intro hh
      apply hnot
      apply (mem_energyBoundaryBad f x w.re).mpr
      left
      linarith
    have htip : |(P f).eval w.re/4| ≠ 1 := by
      intro hh
      apply hnot
      apply (mem_energyBoundaryBad f x w.re).mpr
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hh with hm | hp
      · right; right; linarith
      · right; left; linarith
    have hh := boundaryEnergyIntegrand_regular_continuous f x w.re htip hpole
    rw [he] at hh
    exact hh.mono (fun _ hz => hz.1)

lemma energy_tip_residue (f : Flux) (x ℓ E : ℝ) (hx : x ∈ band)
    (hℓ : ℓ = -1 ∨ ℓ = 1) (hE : (P f).eval E = 4*ℓ) :
    Tendsto (fun w : ℂ => (w-(E:ℂ))*boundaryEnergyIntegrand f x w)
      (𝓝[{w : ℂ | 0 < w.im}] (E:ℂ)) (𝓝 (energyBoundaryResidue f x E)) := by
  have hnot : (P f).eval E ≠ 4*x := by
    rw [hE]
    intro hh
    rcases hℓ with rfl | rfl <;> linarith [hx.1,hx.2]
  have hs : (P f).eval E/4 = ℓ := by rw [hE]; ring
  by_cases hd : (P f).derivative.eval E = 0
  · simpa only [energyBoundaryResidue, if_neg hnot, if_pos hd, hs] using
      touching_boundary_residue f x ℓ E hx hℓ hE hd
  · simpa only [energyBoundaryResidue, if_neg hnot, if_neg hd] using
      simple_edge_boundary_residue f x ℓ E hx hℓ hE hd

lemma energy_boundary_residue_all (f : Flux) (x : ℝ) (hx : x ∈ band)
    (E : ℝ) (hE : E ∈ energyBoundaryBad f x) :
    Tendsto (fun w : ℂ => (w-(E:ℂ))*boundaryEnergyIntegrand f x w)
      (𝓝[{w : ℂ | 0 < w.im}] (E:ℂ)) (𝓝 (energyBoundaryResidue f x E)) := by
  rcases (mem_energyBoundaryBad f x E).mp hE with hi | hm | hp
  · have hfilter : 𝓝[{w : ℂ | 0 < w.im}] (E:ℂ) ≤ 𝓝[upperPuncture (E:ℂ)] (E:ℂ) := by
      apply nhdsWithin_mono
      intro w hw
      refine ⟨by simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hw.le, ?_⟩
      intro he
      have hh := congrArg Complex.im he
      simp only [Complex.ofReal_im] at hh
      exact hw.ne' hh
    simpa only [energyBoundaryResidue, if_pos hi] using
      (interior_boundary_residue f x E hx hi).mono_left hfilter
  · exact energy_tip_residue f x (-1) E hx (Or.inl rfl) (by simpa using hm)
  · exact energy_tip_residue f x 1 E hx (Or.inr rfl) (by simpa using hp)

/-- The real part of the vanished upper-energy contour, before the
coarea change of variables: Proposition 9.2, end of Step 2. -/
lemma energy_real_contour_balance (f : Flux) (x : ℝ) (hx : x ∈ band) :
    (∫ E : ℝ, (boundaryEnergyIntegrand f x (E:ℂ)).re) =
      -∑ E ∈ energyBoundaryBad f x, (-Real.pi*Complex.I*energyBoundaryResidue f x E).re := by
  exact indented_upper_contour_real_identity _ _ _
    (fun w hw => boundaryEnergyIntegrand_analytic_upper f x hx w hw)
    (boundary_energy_continuous f x hx) (boundary_real_integrable f x hx)
    (energy_boundary_residue_all f x hx) (boundary_energy_large_arc_vanishes f x hx)

end HarperSquare.ProveEdges
