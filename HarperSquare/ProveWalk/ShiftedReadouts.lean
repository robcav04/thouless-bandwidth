import HarperSquare.ProveWalk.ComplexBranchFlow
import HarperSquare.ProveWalk.SquareRadical

/-! Proposition 6.5, Step 2: actual local elapsed-time
readouts along the displaced branches are analytic in the real
path parameter. Their derivatives are therefore continuous on each
chosen chart piece, as required by dual-time integration. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

lemma BranchStrip.shifted_analytic {f : Flux} {t : ℝ} {C : IncreasingBranches f t}
    (S : BranchStrip C) (j : Fin f.q) (h k : ℝ)
    (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0) :
    AnalyticAt ℝ (shiftedSource S j h) k := by
  let w : ℂ := (k:ℂ)+h*Complex.I
  have him : w.im ≠ 0 := by simpa only [w,Complex.add_im,Complex.ofReal_im,
    Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add] using hh
  have hZ := S.analytic_z j w ⟨hw.1.1.le,hw.1.2.le⟩ hw.2
  have hγ : AnalyticAt ℂ (fun s : ℂ => (complexRapidity s,S.z j s)) w :=
    (complexRapidity_analytic w him).prod hZ
  have hline : AnalyticAt ℝ (fun s : ℝ => (s:ℂ)+h*Complex.I) k :=
    (Complex.ofRealCLM.analyticAt k).add analyticAt_const
  have hγR : AnalyticAt ℝ (fun s : ℂ => (complexRapidity s,S.z j s)) w := hγ.restrictScalars
  exact AnalyticAt.comp (f := fun s : ℝ => (s:ℂ)+h*Complex.I)
    (g := fun s : ℂ => (complexRapidity s,S.z j s)) (x := k) hγR hline

lemma shifted_node_readout_analytic {f : Flux} {t : ℝ} {C : IncreasingBranches f t}
    (S : BranchStrip C) (j : Fin f.q) (h k : ℝ)
    (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (a b : TimePair → ℂ) (T : TimePair → ℂ)
    (ha : AnalyticAt ℂ a (shiftedSource S j h k))
    (hb : AnalyticAt ℂ b (shiftedSource S j h k)) (hb0 : b (shiftedSource S j h k) ≠ 0)
    (hT : AnalyticAt ℂ T (squareQuarticCoordinates
      (a (shiftedSource S j h k),b (shiftedSource S j h k)))) :
    AnalyticAt ℝ (fun s : ℝ => T (squareQuarticCoordinates
      (a (shiftedSource S j h s),b (shiftedSource S j h s)))) k := by
  have hJ : AnalyticAt ℂ squareQuarticCoordinates
      (a (shiftedSource S j h k),b (shiftedSource S j h k)) :=
    analyticAt_fst.prod (squareRadical_analytic _ hb0)
  have hJnode : AnalyticAt ℂ (fun p : TimePair => squareQuarticCoordinates (a p,b p))
      (shiftedSource S j h k) := AnalyticAt.comp (f := fun p : TimePair => (a p,b p))
        (g := squareQuarticCoordinates) (x := shiftedSource S j h k) hJ (ha.prod hb)
  have hF : AnalyticAt ℂ (fun p : TimePair => T (squareQuarticCoordinates (a p,b p)))
      (shiftedSource S j h k) := AnalyticAt.comp
        (f := fun p : TimePair => squareQuarticCoordinates (a p,b p)) (g := T)
        (x := shiftedSource S j h k) hT hJnode
  have hFR : AnalyticAt ℝ (fun p : TimePair => T (squareQuarticCoordinates (a p,b p)))
      (shiftedSource S j h k) := hF.restrictScalars
  exact AnalyticAt.comp (f := shiftedSource S j h)
    (g := fun p : TimePair => T (squareQuarticCoordinates (a p,b p))) (x := k)
    hFR (S.shifted_analytic j h k hw hh)

end HarperSquare.ProveWalk
