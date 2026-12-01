import HarperSquare.ProveWalk.FieldNodeWraps
import HarperSquare.ProveWalk.RationalTraceExpansion

/-! Corollary B.3, root symmetry: the actual axial
recurrences, gain and period trace commute with coefficient embeddings
and root-field automorphisms. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk
variable {F G : Type*} [Field F] [Field G]

lemma fieldAxialStep_map_hom (φ : F →+* G) (a b η : F) :
    (fieldAxialStep a b η).map φ = fieldAxialStep (φ a) (φ b) (φ η) := by
  unfold fieldAxialStep
  rw [Matrix.map_mul]
  congr 1 <;> ext i k <;> fin_cases i <;> fin_cases k <;> simp

lemma fieldAxialProduct_map_hom (φ : F →+* G) (phases : ℕ → F) (n : ℕ) (a b η : F) :
    (fieldAxialProduct phases n a b η).map φ =
      fieldAxialProduct (fun j => φ (phases j)) n (φ a) (φ b) (φ η) := by
  induction n with
  | zero => simp [fieldAxialProduct,ordered]
  | succ n ih =>
    change (fieldAxialStep a b (phases n*η)*fieldAxialProduct phases n a b η).map φ =
      fieldAxialStep (φ a) (φ b) (φ (phases n)*φ η)*
        fieldAxialProduct (fun j => φ (phases j)) n (φ a) (φ b) (φ η)
    rw [Matrix.map_mul,fieldAxialStep_map_hom,ih,map_mul]

variable [Algebra ℂ F] [Algebra ℂ G]

lemma fieldNodeGain_map_hom (φ : F →+* G) (hC : ∀ c : ℂ, φ (algebraMap ℂ F c) = algebraMap ℂ G c)
    (f : Flux) (u z η : F) :
    φ (fieldNodeGain f u z η) = fieldNodeGain f (φ u) (φ z) (φ η) := by
  have hm := fieldAxialProduct_map_hom φ (fun j => algebraMap ℂ F (omega f^j)) f.q (u*z) (z/u) η
  have he := congrArg (fun A : Mat₂ G => A 1 1) hm
  simpa only [fieldNodeGain,Matrix.map_apply,hC,map_mul,map_div₀] using he

lemma fieldNodePolynomial_map_hom (φ : F →+* G)
    (hC : ∀ c : ℂ, φ (algebraMap ℂ F c) = algebraMap ℂ G c) (f : Flux) (u z : F) :
    (fieldNodePolynomial f u z).map φ = fieldNodePolynomial f (φ u) (φ z) := by
  have hm := fieldAxialPair_map_hom φ (fun j => algebraMap ℂ F (omega f^j)) f.q (u*z) (z/u)
  simpa only [fieldNodePolynomial,hC,map_mul,map_div₀] using hm.1

lemma fieldD_map_hom (φ : F →+* G) (hC : ∀ c : ℂ, φ (algebraMap ℂ F c) = algebraMap ℂ G c)
    (f : Flux) (u z : F) : φ (fieldD f u z) = fieldD f (φ u) (φ z) := by
  unfold fieldD
  rw [ordered_trace_map φ]
  apply congrArg (fun A : ℕ → Mat₂ G => (ordered A f.q).trace)
  funext j
  rw [rowOver_map φ,hC,map_neg,map_one]

end HarperSquare.ProveWalk
