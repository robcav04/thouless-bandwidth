import HarperSquare.Reduction

noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.MainSteps

/-- Corollary 3.5(ii): take the degree-one coefficient already obtained
from the stopped Fourier sum and Section 8's leading coefficient; the
reference coefficient is zero. -/
lemma first_centre_from_coefficients (f : Flux) :
    deriv (g f) 0 = chi f/f.q := by
  have hc := congrArg Prod.fst
    (centre_exact prop7 mean_interface.mean section7_measurements f)
  have hr : deriv M 0 = 0 := by
    simpa [taylor, iteratedDeriv_one] using
      (Preprint.reference_taylor_coefficients 0).2.1
  have hg := (density_analytic f 0 (show (0:ℝ) ∈ band by constructor <;> norm_num)).differentiableAt
  have hm := reference_analytic_centre.differentiableAt
  have he : deriv (error f) 0 = deriv (g f) 0 - deriv M 0 :=
    (hg.hasDerivAt.sub hm.hasDerivAt).deriv
  simpa [centreError, taylor, iteratedDeriv_one, he, hr] using hc

end HarperSquare.MainSteps

namespace HarperSquare

/-- Corollary 3.5(ii), linear density coefficient, from the Fourier and
regular-coordinate coefficient argument above. -/
theorem density_first_centre (f : Flux) : deriv (g f) 0 = chi f/f.q :=
  MainSteps.first_centre_from_coefficients f

end HarperSquare
