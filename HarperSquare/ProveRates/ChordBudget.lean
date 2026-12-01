import HarperSquare.LayerProofs.Chords

/-! Proposition 8.2, Step 3: linear sine concavity, the permutation of
primitive-root chords, and the harmonic budget q(1+log q)/2. -/
noncomputable section
open Finset
namespace HarperSquare.Preprint

lemma inverse_sine_linear (θ : ℝ) (hθ : 0 < θ) (hhalf : θ ≤ Real.pi/2) :
    (2*Real.sin θ)⁻¹ ≤ Real.pi/(4*θ) := by
  have hs := Real.mul_le_sin hθ.le hhalf
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  apply (inv_le_iff_one_le_mul₀' (mul_pos (by norm_num) hsin)).mpr
  have hh := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ Real.pi/(2*θ) by positivity)
  have he : (2/Real.pi*θ)*(Real.pi/(2*θ)) = 1 := by field_simp <;> ring
  rw [he] at hh
  calc
    1 ≤ Real.sin θ*(Real.pi/(2*θ)) := hh
    _ = _ := by ring

end HarperSquare.Preprint
