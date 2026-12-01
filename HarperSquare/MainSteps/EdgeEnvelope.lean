import HarperSquare.ProveEdges.CauchyLimits
import HarperSquare.ProveEdges.Schwarz

noncomputable section
open scoped Topology
open Set
namespace HarperSquare.MainSteps

/-- Section 3, Step 2: the b=0 consequence of Proposition 2.3.
Use the same positive Cauchy response and slit Schwarz comparison as
`Preprint.edge_propagation`, below its later assembly module. -/
lemma density_edge_bound (f : Flux) (x : ℝ) (hx : x ∈ band) :
    weightedHeight f x ≤ 1+|x| := by
  have hcmp : ∀ x₀ x : ℝ, -1 < x₀ → x₀ ≤ x → x < 1 →
      (1-x)/(1-x₀)*weightedHeight f x₀ ≤ weightedHeight f x ∧
      weightedHeight f x ≤ (1+x)/(1+x₀)*weightedHeight f x₀ :=
    ProveEdges.slit_weighted_comparison (ProveEdges.positiveResponse f) (g f)
      (ProveEdges.positiveResponse_analytic f).differentiableOn
      (ProveEdges.positiveResponse_positive f)
      (fun y _ => ProveEdges.positiveResponse_real f y)
  have hz : weightedHeight f 0 = 1 := by simp [weightedHeight, prop1_centre f]
  exact (ProveEdges.edge_comparison_consequences (weightedHeight f) hz hcmp).2.2.2 x hx

/-- Section 3, Step 2: positivity and 1+|x| ≤ 2 give a uniform
weighted majorant, without the exterior fold representation of Section 9. -/
lemma weighted_density_bound (f : Flux) (x : ℝ) (hx : x ∈ band) :
    |Real.sqrt (1-x^2)*g f x| ≤ 2 := by
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (density_nonnegative f x))]
  exact (density_edge_bound f x hx).trans (by linarith [abs_lt.mpr hx])

end HarperSquare.MainSteps
