import HarperSquare.Parity
import HarperSquare.PreprintRotation

noncomputable section
namespace HarperSquare.ProveEdges

/-- Corollary 9.6(ii): Theorem 1.3 bounds both odd-period half-sides by M. -/
lemma odd_lower_side (f : Flux) (hq : Odd f.q) (s : ℝ) (hs : s = -1 ∨ s = 1)
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) : g f (s*x) ≤ M (s*x) := by
  obtain ⟨_, he, hlt⟩ := (prop16 input_rotation_interface.1).odd f hq x hx hx1
  rcases hs with rfl | rfl
  · simpa only [neg_one_mul, reference_even, ← he] using hlt.le
  · simpa only [one_mul] using hlt.le

/-- Corollary 9.6(ii): the lower even-period half-side is opposite χ. -/
lemma even_lower_side (f : Flux) (hq : Even f.q)
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    g f ((-chi f)*x) ≤ M ((-chi f)*x) := by
  have hlt := ((prop16 input_rotation_interface.1).even f hq x hx hx1).1
  rcases chi_even_values f hq with hc | hc
  · simpa [hc, reference_even] using hlt.le
  · simpa [hc] using hlt.le

end HarperSquare.ProveEdges
