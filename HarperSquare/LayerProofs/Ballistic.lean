import HarperSquare.LayerProofs.ExchangeValues
import HarperSquare.Core
import HarperSquare.LayerProofs.Algebra
import HarperSquare.LayerProofs.Legendre

noncomputable section
open MeasureTheory
namespace HarperSquare.LayerProofs

theorem chi_odd_flux (f : Flux) (hq : Odd f.q) : chi f = 0 := by
  obtain ⟨m,hm⟩ := hq
  unfold chi
  rw [hm]
  push_cast
  rw [show Real.pi*(2*(m:ℝ)+1)/2 = (m:ℝ)*Real.pi+Real.pi/2 by ring, Real.cos_add]
  simp [Real.sin_nat_mul_pi, Real.cos_pi_div_two]

end HarperSquare.LayerProofs
