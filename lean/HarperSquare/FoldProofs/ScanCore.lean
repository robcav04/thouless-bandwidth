import HarperSquare.FoldProofs.ScanGeometry
import HarperSquare.FoldProofs.Elementary
import Mathlib.MeasureTheory.Measure.GiryMonad

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.FoldProofs

/- These definitions are definitionally equal to the scan definitions in
Interfaces/Supplement. Keeping the shared argument before Interfaces avoids
a dependency cycle. -/
def phaseRoots (f : Flux) (k s : ℝ) : Set ℂ :=
  {z | ‖z‖=1 ∧ D f (rapidity k) z=4*s}

def phaseDensity (f : Flux) (k s : ℝ) : ℝ :=
  (2*f.q:ℝ)/|Real.sin k| * ∑' z : phaseRoots f k s, ‖(Dtheta f (rapidity k) z.val)⁻¹‖

def phaseScan (f : Flux) (k : ℝ) : Measure ℝ :=
  ENNReal.ofReal (f.q/(2*|Real.sin k|)) •
    Measure.map (scanLevel f k) (volume.restrict (Ioc (0:ℝ) (2*Real.pi)))

def averagedPhaseScan (f : Flux) : Measure ℝ :=
  Measure.bind ((ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc (0:ℝ) (2*Real.pi))) (phaseScan f)

theorem phaseDensity_nonnegative (f : Flux) (k s : ℝ) : 0 ≤ phaseDensity f k s := by
  exact mul_nonneg (div_nonneg (by positivity) (abs_nonneg _)) (tsum_nonneg fun z => norm_nonneg _)

theorem phaseScan_at_stop (f : Flux) (k : ℝ) (hk : Real.sin k=0) : phaseScan f k=0 := by
  simp only [phaseScan,hk,abs_zero,mul_zero,div_zero,ENNReal.ofReal_zero,zero_smul]

theorem phaseDensity_band (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0) (s : ℝ) (hs : s ∈ band) :
    phaseDensity f k s=R f k (4*s) := by
  classical
  rw [R,ite_eq_right hk,runningR,phaseDensity]
  congr 1
  unfold phaseRoots
  rw [band_trace_roots f k s hk hs]
  rw [Finset.tsum_subtype' (tickRoots f k (4*s)) (fun z : ℂ => ‖(Dtheta f (rapidity k) z)⁻¹‖)]
  apply Finset.sum_congr rfl
  intro z hz
  have hunit := ((prop6a_simple f k (4*s) hk (by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    nlinarith [abs_lt.mpr hs])).2 z hz).1
  rw [inverse_theta_norm f (rapidity k) z hunit]
  simp only [phaseSlope,one_div]

end HarperSquare.FoldProofs
