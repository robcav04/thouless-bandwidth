import HarperSquare.FoldProofs.ScanAnalysis
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

noncomputable section
open scoped Topology Matrix.Norms.L2Operator
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.FoldProofs

def scanLevel (f : Flux) (k θ : ℝ) : ℝ := (D f (rapidity k) (phase θ)).re/4

theorem scanLevel_analytic (f : Flux) (k θ : ℝ) : AnalyticAt ℝ (scanLevel f k) θ := by
  have hp : AnalyticAt ℝ phase θ := by
    have he : AnalyticAt ℝ Complex.exp ((θ:ℂ)*Complex.I) :=
      (analyticAt_cexp (z := (θ:ℂ)*Complex.I)).restrictScalars
    have hc : AnalyticAt ℝ (fun x : ℝ => (x:ℂ)*Complex.I) θ := by
      exact (Complex.ofRealCLM.analyticAt θ).mul analyticAt_const
    exact he.comp (f := fun x : ℝ => (x:ℂ)*Complex.I) hc
  have hd : AnalyticAt ℝ (D f (rapidity k)) (phase θ) :=
    (trace_analytic f (rapidity k) (phase θ) (Complex.exp_ne_zero _)).restrictScalars
  change AnalyticAt ℝ (fun x : ℝ => (D f (rapidity k) (phase x)).re/4) θ
  simpa only [Function.comp_apply,Complex.reCLM_apply] using
    ((Complex.reCLM.analyticAt _).comp (hd.comp hp)).div_const (c := (4:ℝ))

theorem scanLevel_hasDerivAt (f : Flux) (k θ : ℝ) :
    HasDerivAt (scanLevel f k) ((Dtheta f (rapidity k) (phase θ)).re/4) θ := by
  have hd := (trace_analytic f (rapidity k) (phase θ) (Complex.exp_ne_zero _)).differentiableAt.hasDerivAt
  have he : HasDerivAt (fun w : ℂ => Complex.exp (w*Complex.I))
      (Complex.exp ((θ:ℂ)*Complex.I)*Complex.I) (θ:ℂ) := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp ((θ:ℂ)*Complex.I)).comp (θ:ℂ)
      ((hasDerivAt_id (θ:ℂ)).mul_const Complex.I)
  have hh := (hd.comp (θ:ℂ) he).real_of_complex
  change HasDerivAt (fun t : ℝ => (D f (rapidity k) (phase t)).re/4) _ θ
  simpa only [Dtheta,phase,Function.comp_apply,mul_comm,mul_left_comm,mul_assoc] using hh.div_const 4

theorem scanLevel_deriv (f : Flux) (k θ : ℝ) :
    deriv (scanLevel f k) θ=(Dtheta f (rapidity k) (phase θ)).re/4 :=
  (scanLevel_hasDerivAt f k θ).deriv

theorem scanLevel_deriv_nonzero (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0) :
    ∃ θ, deriv (scanLevel f k) θ ≠ 0 := by
  have hs := prop6a_simple f k 0 hk (by norm_num)
  have hcard : 0 < (tickRoots f k 0).card := by rw [hs.1]; have := f.q_pos; omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hcard
  have hunit := (hs.2 z hz).1
  have hn := (hs.2 z hz).2.2
  have hreal : (Dtheta f (rapidity k) z).re ≠ 0 := by
    intro hzero
    apply hn
    exact Complex.ext hzero (trace_theta_real f (rapidity k) z hunit)
  obtain ⟨θ,hθ⟩ := (Complex.norm_eq_one_iff z).mp hunit
  change phase θ=z at hθ
  refine ⟨θ,?_⟩
  rw [scanLevel_deriv,hθ]
  exact div_ne_zero hreal (by norm_num)

theorem scanLevel_nonconstant (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0) :
    ¬ ∃ c : ℝ, ∀ θ, scanLevel f k θ=c := by
  obtain ⟨θ,hθ⟩ := scanLevel_deriv_nonzero f k hk
  rintro ⟨c,hc⟩
  have he : scanLevel f k=(fun _ => c) := funext hc
  rw [he,deriv_const] at hθ
  exact hθ rfl

end HarperSquare.FoldProofs
