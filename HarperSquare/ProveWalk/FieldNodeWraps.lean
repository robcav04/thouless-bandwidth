import HarperSquare.ProveWalk.FieldAxialTrace

/-! Proposition 6.1 and Corollary B.3: at each actual
backward-node root the nonzero launch gain and eta^q give the free
wraps. The gain is also the literal restored cleared recurrence. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace HarperSquare.ProveWalk

lemma fieldAxialPair_map_hom {F G : Type*} [Field F] [Field G] (φ : F →+* G)
    (phases : ℕ → F) (n : ℕ) (a b : F) :
    (fieldAxialPair phases a b n).1.map φ =
      (fieldAxialPair (fun j => φ (phases j)) (φ a) (φ b) n).1 ∧
    (fieldAxialPair phases a b n).2.map φ =
      (fieldAxialPair (fun j => φ (phases j)) (φ a) (φ b) n).2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fieldAxialPair]
  | one => simp [fieldAxialPair]
  | more n ih₀ ih₁ => constructor <;> simp [fieldAxialPair,ih₁.1,ih₁.2]

variable {F : Type*} [Field F] [Algebra ℂ F]

def fieldNodePolynomial (f : Flux) (u z : F) : F[X] :=
  (fieldAxialPair (fun j => algebraMap ℂ F (omega f^j)) (u*z) (z/u) f.q).1

def fieldNodeGain (f : Flux) (u z η : F) : F :=
  (fieldAxialProduct (fun j => algebraMap ℂ F (omega f^j)) f.q (u*z) (z/u) η) 1 1

lemma fieldNodeGain_eq_cleared (f : Flux) (u z η : F) (hu : u ≠ 0) (hz : z ≠ 0) (hη : η ≠ 0) :
    fieldNodeGain f u z η = (z/u)*
      (fieldAxialPair (fun j => algebraMap ℂ F (omega f^j)) (u*z) (z/u) f.q).2.eval η /
        η^(f.q-1) := by
  have hb : z/u ≠ 0 := div_ne_zero hz hu
  have hphase : ∀ j, j < f.q → algebraMap ℂ F (omega f^j) ≠ 0 :=
    fun j hj => fieldConstant_ne_zero (omega f^j) (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hQ := (fieldAxialPair_transfer _ f.q f.q_pos (by simp) hphase (u*z) (z/u) η
    (mul_ne_zero hu hz) hb hη).2
  change _ = η^(f.q-1)/(z/u)*fieldNodeGain f u z η at hQ
  have he :
      (fieldAxialPair (fun j => algebraMap ℂ F (omega f^j)) (u*z) (z/u) f.q).2.eval η*(z/u) =
        η^(f.q-1)*fieldNodeGain f u z η := by
    rw [hQ]
    field_simp [hb]
  apply (eq_div_iff (pow_ne_zero _ hη)).mpr
  linear_combination -he

lemma field_node_free_wraps (f : Flux) (u z η : F) (hu : u ≠ 0) (hz : z ≠ 0) (hη : η ≠ 0)
    (hnode : (fieldNodePolynomial f u z).eval η = 0) :
    fieldNodeGain f u z η ≠ 0 ∧
      fieldD f u z = η^f.q+(η^f.q)⁻¹+fieldNodeGain f u z η+(fieldNodeGain f u z η)⁻¹ := by
  have hb : z/u ≠ 0 := div_ne_zero hz hu
  have hphase : ∀ j, j < f.q → algebraMap ℂ F (omega f^j) ≠ 0 :=
    fun j hj => fieldConstant_ne_zero (omega f^j) (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hP := (fieldAxialPair_transfer _ f.q f.q_pos (by simp) hphase (u*z) (z/u) η
    (mul_ne_zero hu hz) hb hη).1
  have h01 : (fieldAxialProduct (fun j => algebraMap ℂ F (omega f^j)) f.q (u*z) (z/u) η) 0 1 = 0 :=
    (mul_eq_zero.mp (hP.symm.trans hnode)).resolve_left
      (div_ne_zero (mul_ne_zero (mul_ne_zero hu hz) (pow_ne_zero _ hη)) hb)
  have hdet := fieldAxialProduct_det (fun j => algebraMap ℂ F (omega f^j)) f.q (u*z) (z/u) η hb
  rw [Matrix.det_fin_two,h01,zero_mul,sub_zero] at hdet
  have hG : fieldNodeGain f u z η ≠ 0 := by
    intro he
    change _*fieldNodeGain f u z η = 1 at hdet
    rw [he,mul_zero] at hdet
    exact zero_ne_one hdet
  have h00 : (fieldAxialProduct (fun j => algebraMap ℂ F (omega f^j)) f.q (u*z) (z/u) η) 0 0 =
      (fieldNodeGain f u z η)⁻¹ := by
    apply mul_right_cancel₀ hG
    rw [inv_mul_cancel₀ hG]
    exact hdet
  have htr : (fieldAxialProduct (fun j => algebraMap ℂ F (omega f^j)) f.q (u*z) (z/u) η).trace =
      (fieldNodeGain f u z η)⁻¹+fieldNodeGain f u z η := by
    rw [Matrix.trace_fin_two,h00]
    rfl
  refine ⟨hG,?_⟩
  have ht := field_axial_trace f u z η hu hz hη
  rw [htr] at ht
  linear_combination -ht

end HarperSquare.ProveWalk
