import HarperSquare.ProveEdges.BandRoot

noncomputable section
open scoped Topology
open Filter Bornology
namespace HarperSquare.EdgeSteps
open ProveEdges

/-- Proposition 9.2, Step 1: the chosen band square root has the
normalisation R_B(z)~z at infinity, as an actual ratio limit. -/
lemma bandRoot_ratio_at_infinity :
    Tendsto (fun z : ℂ => bandRoot z/z) (cobounded ℂ) (𝓝 1) := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have ha : Tendsto (fun z : ℂ => 1-(z⁻¹)^2) (cobounded ℂ) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hi.pow 2)
  have hs : ContinuousAt Complex.sqrt (1:ℂ) :=
    (Complex.differentiableOn_sqrt.differentiableAt
      (Complex.isOpen_slitPlane.mem_nhds (by left; norm_num : (1:ℂ) ∈ Complex.slitPlane))).continuousAt
  have ht := hs.tendsto.comp ha
  have heq : (fun z : ℂ => bandRoot z/z) =ᶠ[cobounded ℂ]
      (fun z : ℂ => Complex.sqrt (1-(z⁻¹)^2)) := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
    have hn : z ≠ 0 := by intro h; simp [h] at hz; norm_num at hz
    unfold bandRoot
    field_simp
  simpa using ht.congr' heq.symm

end HarperSquare.EdgeSteps
