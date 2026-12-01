import HarperSquare.StopProofs.SplitStep
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.StopProofs

lemma arccos_analytic (x : ℝ) (hx : |x|<1) : AnalyticAt ℝ Real.arccos x := by
  let a := Real.arccos x
  have ha : a ∈ Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr (abs_lt.mp hx).2, Real.arccos_lt_pi.mpr (abs_lt.mp hx).1⟩
  have hs : Real.sin a≠0 := (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
  have hc : AnalyticAt ℝ Real.cos a := Real.analyticAt_cos
  have hd : deriv Real.cos a≠0 := by simpa using neg_ne_zero.mpr hs
  have heq : (Real.arccos ∘ Real.cos)=ᶠ[𝓝 a] id := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with y hy
    exact Real.arccos_cos hy.1.le hy.2.le
  have hi : AnalyticAt ℝ (Real.arccos ∘ Real.cos) a := analyticAt_id.congr heq.symm
  have h := (analyticAt_comp_iff_of_deriv_ne_zero hc hd).mp hi
  simpa [a, Real.cos_arccos (abs_lt.mp hx).1.le (abs_lt.mp hx).2.le] using h

lemma phase_analytic (a : ℝ) : AnalyticAt ℝ phase a := by
  have hc : AnalyticAt ℝ (fun a : ℝ => (Real.cos a:ℂ)) a :=
    (Complex.ofRealCLM.analyticAt _).comp Real.analyticAt_cos
  have hs : AnalyticAt ℝ (fun a : ℝ => (Real.sin a:ℂ)) a :=
    (Complex.ofRealCLM.analyticAt _).comp Real.analyticAt_sin
  have h := hc.add (hs.mul (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => Complex.I) a))
  convert h using 1
  funext a
  exact phase_euler a

def sineQuotient : ℝ → ℝ := dslope Real.sin 0

lemma sineQuotient_analytic : AnalyticAt ℝ sineQuotient 0 := by
  obtain ⟨p,hp⟩ := (Real.analyticAt_sin : AnalyticAt ℝ Real.sin 0)
  exact hp.has_fpower_series_dslope_fslope.analyticAt

lemma sineQuotient_zero : sineQuotient 0=1 := by simp [sineQuotient, dslope_same]

lemma sineQuotient_identity (k : ℝ) : k*sineQuotient k=Real.sin k := by
  simpa [sineQuotient] using sub_smul_dslope Real.sin 0 k

end HarperSquare.StopProofs
