import HarperSquare.ProveEdges.BandRootBoundary

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Complex ComplexOrder Set Filter
namespace HarperSquare.ProveEdges

def upperBandBranch (z : ℂ) : ℂ := Complex.I*Complex.sqrt (1-z^2)

lemma upperBandBranch_sq (z : ℂ) : (upperBandBranch z)^2 = z^2-1 := by
  have hs (w : ℂ) : Complex.sqrt w^2 = w :=
    Complex.cpow_nat_inv_pow w (by decide : (2:ℕ) ≠ 0)
  rw [upperBandBranch, mul_pow, Complex.I_sq, hs]
  ring

lemma upperBandBranch_real (x : ℝ) (hx : |x| < 1) :
    upperBandBranch x = Complex.I*(Real.sqrt (1-x^2):ℂ) := by
  have harg : (1:ℂ)-(x:ℂ)^2 = ((1-x^2:ℝ):ℂ) := by push_cast; ring
  have hnonneg : 0 ≤ 1-x^2 := by nlinarith [abs_lt.mp hx]
  unfold upperBandBranch
  rw [harg, Complex.sqrt_of_nonneg (by exact_mod_cast hnonneg), Complex.ofReal_re]

lemma upperBandBranch_analytic (x : ℝ) (hx : |x| < 1) :
    AnalyticAt ℂ upperBandBranch (x:ℂ) := by
  change AnalyticAt ℂ (fun w : ℂ => Complex.I*Complex.sqrt (1-w^2)) (x:ℂ)
  have harg : 1-(x:ℂ)^2 ∈ Complex.slitPlane := by
    left
    rw [show (1:ℂ)-(x:ℂ)^2 = ((1-x^2:ℝ):ℂ) by push_cast; ring, Complex.ofReal_re]
    nlinarith [abs_lt.mp hx]
  have hs : AnalyticAt ℂ Complex.sqrt (1-(x:ℂ)^2) :=
    Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds harg)
  have hinner : AnalyticAt ℂ (fun w : ℂ => 1-w^2) (x:ℂ) :=
    analyticAt_const.sub (analyticAt_id.pow 2)
  exact analyticAt_const.mul (hs.comp (f := fun w : ℂ => 1-w^2) hinner)

end HarperSquare.ProveEdges
