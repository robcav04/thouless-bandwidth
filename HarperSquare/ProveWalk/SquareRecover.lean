import HarperSquare.ProveWalk.SquareRadical
import HarperSquare.ProveWalk.RegularFlow

/-! Lemma 6.4(ii): recover the free-square coordinate z
from the printed radical on a finite quartic patch. These identities
also hold near u=0 on the resolved physical oval. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

def recoveredSquareZ (x : ℝ) (p : TimePair) : ℂ :=
  (2*(x:ℂ)*p.1-Complex.I*p.2)/(1+p.1^2)

lemma recovered_square_z_data (x : ℝ) (p : Preprint.SquarePatch x)
    (hd : 1+p.val.1^2 ≠ 0) :
    recoveredSquareZ x p.val ≠ 0 ∧
      (recoveredSquareZ x p.val)⁻¹ = (2*(x:ℂ)*p.val.1+Complex.I*p.val.2)/(1+p.val.1^2) := by
  let z := recoveredSquareZ x p.val
  let w := (2*(x:ℂ)*p.val.1+Complex.I*p.val.2)/(1+p.val.1^2)
  have he : p.val.2^2 = Preprint.squareQuartic x p.val.1 := p.property
  unfold Preprint.squareQuartic at he
  have hn : (2*(x:ℂ)*p.val.1-Complex.I*p.val.2)*
      (2*(x:ℂ)*p.val.1+Complex.I*p.val.2) = (1+p.val.1^2)^2 := by
    linear_combination (norm := (ring_nf <;> simp only [Complex.I_sq] <;> ring)) he
  have hm : z*w = 1 := by
    dsimp only [z,w,recoveredSquareZ]
    rw [div_mul_div_comm,hn]
    field_simp [hd]
  have hz : z ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hm
    exact zero_ne_one hm
  refine ⟨hz,?_⟩
  apply mul_left_cancel₀ hz
  rw [mul_inv_cancel₀ hz,hm]

lemma recovered_square_level (x : ℝ) (p : Preprint.SquarePatch x)
    (hu : p.val.1 ≠ 0) (hd : 1+p.val.1^2 ≠ 0) :
    squareLevel (p.val.1,recoveredSquareZ x p.val) = (x:ℂ) := by
  have hzi := (recovered_square_z_data x p hd).2
  dsimp only [squareLevel,hop]
  rw [hzi]
  unfold recoveredSquareZ
  field_simp [hu,hd]
  <;> ring

lemma recovered_square_radical (x : ℝ) (p : Preprint.SquarePatch x)
    (hd : 1+p.val.1^2 ≠ 0) :
    squareRadical (p.val.1,recoveredSquareZ x p.val) = p.val.2 := by
  have hzi := (recovered_square_z_data x p hd).2
  dsimp only [squareRadical]
  rw [hzi]
  unfold recoveredSquareZ
  field_simp [hd]
  <;> ring_nf
  <;> simp only [Complex.I_sq]
  <;> ring

lemma recovered_square_first_velocity (x : ℝ) (p : Preprint.SquarePatch x)
    (hu : p.val.1 ≠ 0) (hd : 1+p.val.1^2 ≠ 0) :
    (Preprint.flowVelocity freeFlux (p.val.1,recoveredSquareZ x p.val)).1 = p.val.2/2 := by
  rw [squareRadical_fst_velocity (p.val.1,recoveredSquareZ x p.val) ⟨hu,(recovered_square_z_data x p hd).1⟩,
    recovered_square_radical x p hd]

end HarperSquare.ProveWalk

