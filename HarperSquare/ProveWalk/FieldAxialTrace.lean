import HarperSquare.ProveWalk.FieldAxialModel
import HarperSquare.ProveWalk.AxialTraceProof

/-! Proposition 6.1 and Corollary B.3: the proved
Laurent-polynomial axial trace identity is evaluated in the node
splitting field. This is the same period trace, with its literal
ordered rows; no additional trace identity is assumed. -/
set_option autoImplicit false
noncomputable section
open Matrix
namespace HarperSquare.ProveWalk
variable {K : Type*} [Field K] [Algebra ℂ K]

def traceLaurentFieldEval (u η z : Kˣ) : TraceLaurent →+* K :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂
    (LaurentPolynomial.eval₂ (algebraMap ℂ K) u) η) z

@[simp] lemma traceLaurentFieldEval_u (u η z : Kˣ) :
    traceLaurentFieldEval u η z (traceLaurentU : TraceLaurent) = (u:K) := by
  simp [traceLaurentFieldEval,traceLaurentU,laurentVariableUnit,
    LaurentPolynomial.eval₂_C,LaurentPolynomial.eval₂_T]

@[simp] lemma traceLaurentFieldEval_eta (u η z : Kˣ) :
    traceLaurentFieldEval u η z (traceLaurentEta : TraceLaurent) = (η:K) := by
  simp [traceLaurentFieldEval,traceLaurentEta,laurentVariableUnit,
    LaurentPolynomial.eval₂_C,LaurentPolynomial.eval₂_T]

@[simp] lemma traceLaurentFieldEval_z (u η z : Kˣ) :
    traceLaurentFieldEval u η z (traceLaurentZ : TraceLaurent) = (z:K) := by
  simp [traceLaurentFieldEval,traceLaurentZ,laurentVariableUnit,LaurentPolynomial.eval₂_T]

@[simp] lemma traceLaurentFieldEval_constant (u η z : Kˣ) (c : ℂ) :
    traceLaurentFieldEval u η z (traceLaurentConstant c) = algebraMap ℂ K c := by
  simp [traceLaurentFieldEval,traceLaurentConstant,LaurentPolynomial.eval₂_C]

@[simp] lemma traceLaurentFieldEval_phase (f : Flux) (u η z : Kˣ) (j : ℕ) :
    traceLaurentFieldEval u η z (traceLaurentPhase f j : TraceLaurent) =
      algebraMap ℂ K (omega f^j)*(η:K) := by
  simp [traceLaurentPhase]

def fieldD (f : Flux) (u z : K) : K :=
  (ordered (fun j => rowOver (algebraMap ℂ K (omega f)) u z (-1) j) f.q).trace

lemma traceLaurentFieldEval_axialStep (f : Flux) (u η z : Kˣ) (j : ℕ) :
    (traceLaurentAxialStep f j).map (traceLaurentFieldEval u η z) =
      fieldAxialStep ((u:K)*z) ((z:K)/u) (algebraMap ℂ K (omega f^j)*(η:K)) := by
  unfold traceLaurentAxialStep fieldAxialStep
  rw [Matrix.map_mul]
  congr 1 <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [map_units_inv,div_eq_mul_inv]

lemma traceLaurentFieldEval_diagonalStep (f : Flux) (u η z : Kˣ) (j : ℕ) :
    (traceLaurentDiagonalStep f j).map (traceLaurentFieldEval u η z) =
      rowOver (algebraMap ℂ K (omega f)) (u:K) (z:K) (-1) j := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [traceLaurentDiagonalStep,rowOver,map_units_inv,div_eq_mul_inv]

lemma traceLaurentFieldEval_axial (f : Flux) (u η z : Kˣ) :
    traceLaurentFieldEval u η z (traceLaurentAxial f) =
      (fieldAxialProduct (fun j => algebraMap ℂ K (omega f^j)) f.q
        ((u:K)*z) ((z:K)/u) (η:K)).trace := by
  have hm := ringMatrix₂Product_map (traceLaurentFieldEval u η z) (traceLaurentAxialStep f) f.q
  have hs : (fun j => (traceLaurentAxialStep f j).map (traceLaurentFieldEval u η z)) =
      (fun j => fieldAxialStep ((u:K)*z) ((z:K)/u) (algebraMap ℂ K (omega f^j)*(η:K))) := by
    funext j
    exact traceLaurentFieldEval_axialStep f u η z j
  rw [hs,ringMatrix₂Product_eq_ordered] at hm
  have ht := congrArg Matrix.trace hm
  simpa only [traceLaurentAxial,fieldAxialProduct,Matrix.trace_fin_two,Matrix.map_apply,map_add] using ht

lemma traceLaurentFieldEval_diagonal (f : Flux) (u η z : Kˣ) :
    traceLaurentFieldEval u η z (traceLaurentDiagonal f) = fieldD f (u:K) (z:K) := by
  have hm := ringMatrix₂Product_map (traceLaurentFieldEval u η z) (traceLaurentDiagonalStep f) f.q
  have hs : (fun j => (traceLaurentDiagonalStep f j).map (traceLaurentFieldEval u η z)) =
      (fun j => rowOver (algebraMap ℂ K (omega f)) (u:K) (z:K) (-1) j) := by
    funext j
    exact traceLaurentFieldEval_diagonalStep f u η z j
  rw [hs,ringMatrix₂Product_eq_ordered] at hm
  have ht := congrArg Matrix.trace hm
  simpa only [traceLaurentDiagonal,fieldD,Matrix.trace_fin_two,Matrix.map_apply,map_add] using ht

lemma field_axial_trace (f : Flux) (u z η : K) (hu : u ≠ 0) (hz : z ≠ 0) (hη : η ≠ 0) :
    (fieldAxialProduct (fun j => algebraMap ℂ K (omega f^j)) f.q (u*z) (z/u) η).trace =
      fieldD f u z-η^f.q-(η^f.q)⁻¹ := by
  let u₀ := Units.mk0 u hu
  let η₀ := Units.mk0 η hη
  let z₀ := Units.mk0 z hz
  have he := congrArg (traceLaurentFieldEval u₀ η₀ z₀) (traceLaurentDifference_zero f)
  simp only [traceLaurentDifference,map_add,map_sub,map_pow,map_zero,
    traceLaurentFieldEval_axial,traceLaurentFieldEval_diagonal,
    traceLaurentFieldEval_eta,map_units_inv,inv_pow,Units.val_mk0] at he
  dsimp only [u₀,η₀,z₀,Units.val_mk0] at he
  simp only [map_pow]
  linear_combination he

end HarperSquare.ProveWalk
