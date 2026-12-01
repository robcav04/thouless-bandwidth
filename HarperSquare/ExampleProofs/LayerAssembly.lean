import HarperSquare.Reduction

noncomputable section
open scoped Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.ExampleProofs

/-- A single example's proved mean suffices; no general mean interface is used. -/
theorem mean_taylor_at (f : Flux)
    (hmean : ∀ x ∈ band, B f 0 (4*x) = (M x : ℂ)) (d : ℕ) :
    (4:ℂ)^d*layerTaylor f 0 d = ((taylor M d:ℝ):ℂ) := by
  have he : (fun x => B f 0 (4*x)) =ᶠ[𝓝 0] (fun x => (M x:ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ band by constructor <;> norm_num)] with x hx
    exact hmean x hx
  have ht : taylor (fun x => B f 0 (4*x)) d = taylor (fun x => (M x:ℂ)) d := by
    unfold taylor
    rw [he.iteratedDeriv_eq]
  rw [taylor_dilate, taylor_real_cast M d reference_analytic_centre.contDiffAt] at ht
  simpa only [layerTaylor, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_ofNat] using ht

end HarperSquare.ExampleProofs
