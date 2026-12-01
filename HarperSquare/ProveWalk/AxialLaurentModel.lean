import HarperSquare.ProveWalk.TraceLaurent
import HarperSquare.ProveWalk.AxialPulse

/-! The actual axial and diagonal traces as Laurent polynomials in
(u,eta,z), for the continuation paragraph of Proposition 6.1. -/
set_option autoImplicit false
noncomputable section
open scoped LaurentPolynomial
open Matrix
namespace HarperSquare.ProveWalk

def traceLaurentPhase (f : Flux) (j : ℕ) : TraceLaurentˣ :=
  Units.map traceLaurentConstant.toMonoidHom
    (Units.mk0 (omega f^j) (pow_ne_zero _ (Complex.exp_ne_zero _)))*traceLaurentEta

@[simp] lemma traceLaurentEval_phase (f : Flux) (u η z : ℂˣ) (j : ℕ) :
    traceLaurentEval u η z (traceLaurentPhase f j : TraceLaurent) = omega f^j*(η:ℂ) := by
  simp [traceLaurentPhase]

def traceLaurentAxialStep (f : Flux) (j : ℕ) : Mat₂ TraceLaurent :=
  let a := traceLaurentU*traceLaurentZ
  let b := traceLaurentZ*traceLaurentU⁻¹
  let η := traceLaurentPhase f j
  !![(↑(b⁻¹):TraceLaurent),1-(η:TraceLaurent)*↑(a⁻¹);0,1]*
    !![1,0;(a:TraceLaurent)-↑(η⁻¹),(b:TraceLaurent)]

def traceLaurentDiagonalStep (f : Flux) (j : ℕ) : Mat₂ TraceLaurent :=
  let u : TraceLaurent := traceLaurentU
  let ui : TraceLaurent := ↑(traceLaurentU⁻¹)
  let z : TraceLaurent := traceLaurentZ
  let zi : TraceLaurent := ↑(traceLaurentZ⁻¹)
  !![(u+ui)*zi,u+traceLaurentConstant (omega f^j)*ui;
    u+traceLaurentConstant ((omega f^j)⁻¹)*ui,(u+ui)*z]

def traceLaurentAxial (f : Flux) : TraceLaurent :=
  (ringMatrix₂Product (traceLaurentAxialStep f) f.q).trace
def traceLaurentDiagonal (f : Flux) : TraceLaurent :=
  (ringMatrix₂Product (traceLaurentDiagonalStep f) f.q).trace
def traceLaurentDifference (f : Flux) : TraceLaurent :=
  traceLaurentAxial f-traceLaurentDiagonal f+(traceLaurentEta:TraceLaurent)^f.q+
    (↑(traceLaurentEta⁻¹):TraceLaurent)^f.q

lemma traceLaurentAxialStep_eval (f : Flux) (u η z : ℂˣ) (j : ℕ) :
    (traceLaurentAxialStep f j).map (traceLaurentEval u η z) =
      landauTransferStep u z (omega f^j*(η:ℂ)) := by
  unfold traceLaurentAxialStep landauTransferStep
  rw [Matrix.map_mul]
  congr 1 <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [map_units_inv,div_eq_mul_inv]

lemma traceLaurentDiagonalStep_eval (f : Flux) (u η z : ℂˣ) (j : ℕ) :
    (traceLaurentDiagonalStep f j).map (traceLaurentEval u η z) = Frow f u z (-1) j := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [traceLaurentDiagonalStep,Frow,rowOver,map_units_inv,div_eq_mul_inv]

lemma traceLaurentAxial_eval (f : Flux) (u η z : ℂˣ) :
    traceLaurentEval u η z (traceLaurentAxial f) =
      (landauTransfer (omega f) f.q u z η).trace := by
  have hm := ringMatrix₂Product_map (traceLaurentEval u η z) (traceLaurentAxialStep f) f.q
  have hs : (fun j => (traceLaurentAxialStep f j).map (traceLaurentEval u η z)) =
      (fun j => landauTransferStep u z (omega f^j*(η:ℂ))) := by
    funext j
    exact traceLaurentAxialStep_eval f u η z j
  rw [hs,ringMatrix₂Product_eq_ordered] at hm
  have ht := congrArg Matrix.trace hm
  simpa only [traceLaurentAxial,landauTransfer,Matrix.trace_fin_two,Matrix.map_apply,map_add] using ht

lemma traceLaurentDiagonal_eval (f : Flux) (u η z : ℂˣ) :
    traceLaurentEval u η z (traceLaurentDiagonal f) = D f u z := by
  have hm := ringMatrix₂Product_map (traceLaurentEval u η z) (traceLaurentDiagonalStep f) f.q
  have hs : (fun j => (traceLaurentDiagonalStep f j).map (traceLaurentEval u η z)) =
      (fun j => Frow f u z (-1) j) := by
    funext j
    exact traceLaurentDiagonalStep_eval f u η z j
  rw [hs,ringMatrix₂Product_eq_ordered] at hm
  have ht := congrArg Matrix.trace hm
  simpa only [traceLaurentDiagonal,D,transfer,Matrix.trace_fin_two,Matrix.map_apply,map_add] using ht

lemma traceLaurentDifference_eval (f : Flux) (u η z : ℂˣ) :
    traceLaurentEval u η z (traceLaurentDifference f) =
      (landauTransfer (omega f) f.q u z η).trace-D f u z+(η:ℂ)^f.q+((η:ℂ)^f.q)⁻¹ := by
  simp [traceLaurentDifference,map_units_inv,inv_pow,traceLaurentAxial_eval,traceLaurentDiagonal_eval]

end HarperSquare.ProveWalk
