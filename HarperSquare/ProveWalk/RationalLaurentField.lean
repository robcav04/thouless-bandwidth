import HarperSquare.ProveWalk.FormalCoordinates
import Mathlib.RingTheory.Derivation.Basic

/-! Corollary B.3: the field of rational expressions in
(u,z), realized as the generated subfield of the iterated Laurent
field. Both logarithmic derivatives preserve it. Thus descent gives
rational primitive coefficients with their Laurent expansions already
embedded, without changing the constant-term convention. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

def logarithmicUHom : IteratedLaurent →+ IteratedLaurent where
  toFun := logarithmicU
  map_zero' := by
    apply HahnSeries.ext
    funext n
    simp [logarithmicU]
  map_add' := by
    intro a b
    apply HahnSeries.ext
    funext n
    simp [logarithmicU]

def logarithmicZHom : IteratedLaurent →+ IteratedLaurent :=
  (formalLogDerivative (LaurentSeries ℂ)).toAddMonoidHom

lemma additive_leibniz_one {F : Type*} [Field F] (D : F →+ F)
    (hm : ∀ a b, D (a*b) = a*D b+b*D a) : D 1 = 0 := by
  have he := hm 1 1
  simp only [one_mul] at he
  linear_combination -he

lemma additive_leibniz_inv {F : Type*} [Field F] (D : F →+ F)
    (hm : ∀ a b, D (a*b) = a*D b+b*D a) (a : F) :
    D a⁻¹ = -a⁻¹^2*D a := by
  by_cases ha : a = 0
  · simp [ha]
  have he := hm a a⁻¹
  rw [mul_inv_cancel₀ ha,additive_leibniz_one D hm] at he
  have hv : a*D a⁻¹ = -a⁻¹*D a := by linear_combination -he
  calc
    D a⁻¹ = a⁻¹*(a*D a⁻¹) := by rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul]
    _ = a⁻¹*(-a⁻¹*D a) := by rw [hv]
    _ = -a⁻¹^2*D a := by ring

lemma differential_closure_mem {F : Type*} [Field F] (s : Set F) (D : F →+ F)
    (hm : ∀ a b, D (a*b) = a*D b+b*D a)
    (hs : ∀ a ∈ s, D a ∈ Subfield.closure s) {a : F} (ha : a ∈ Subfield.closure s) :
    D a ∈ Subfield.closure s := by
  induction ha using Subfield.closure_induction with
  | mem a ha => exact hs a ha
  | one => rw [additive_leibniz_one D hm]; exact (Subfield.closure s).zero_mem
  | add a b ha hb hDa hDb => rw [map_add]; exact (Subfield.closure s).add_mem hDa hDb
  | neg a ha hDa => rw [map_neg]; exact (Subfield.closure s).neg_mem hDa
  | inv a ha hDa =>
    rw [additive_leibniz_inv D hm]
    exact (Subfield.closure s).mul_mem
      ((Subfield.closure s).neg_mem ((Subfield.closure s).pow_mem ((Subfield.closure s).inv_mem ha) 2)) hDa
  | mul a b ha hb hDa hDb =>
    rw [hm]
    exact (Subfield.closure s).add_mem ((Subfield.closure s).mul_mem ha hDb)
      ((Subfield.closure s).mul_mem hb hDa)

def rationalLaurentGenerators : Set IteratedLaurent :=
  Set.range formalConstant ∪ {formalUCoordinate,formalZCoordinate}
def rationalLaurentField : Subfield IteratedLaurent := Subfield.closure rationalLaurentGenerators
abbrev RationalLaurent := ↥rationalLaurentField

lemma rational_constant_mem (c : ℂ) : formalConstant c ∈ rationalLaurentField :=
  Subfield.subset_closure (Set.mem_union_left _ (Set.mem_range_self c))

lemma rational_u_mem : formalUCoordinate ∈ rationalLaurentField :=
  Subfield.subset_closure (Set.mem_union_right _ (Set.mem_insert _ _))

lemma rational_z_mem : formalZCoordinate ∈ rationalLaurentField :=
  Subfield.subset_closure (Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

def rationalConstant : ℂ →+* RationalLaurent where
  toFun := fun c => ⟨formalConstant c,rational_constant_mem c⟩
  map_zero' := Subtype.ext (map_zero formalConstant)
  map_one' := Subtype.ext (map_one formalConstant)
  map_add' := fun a b => Subtype.ext (map_add formalConstant a b)
  map_mul' := fun a b => Subtype.ext (map_mul formalConstant a b)

instance rationalLaurentAlgebra : Algebra ℂ RationalLaurent := rationalConstant.toAlgebra

def rationalUCoordinate : RationalLaurent := ⟨formalUCoordinate,rational_u_mem⟩
def rationalZCoordinate : RationalLaurent := ⟨formalZCoordinate,rational_z_mem⟩

lemma logarithmicU_rational {a : IteratedLaurent} (ha : a ∈ rationalLaurentField) :
    logarithmicU a ∈ rationalLaurentField := by
  apply differential_closure_mem rationalLaurentGenerators logarithmicUHom logarithmicU_mul _ ha
  intro a ha
  rcases ha with ⟨c,rfl⟩ | ha
  · rw [show logarithmicUHom (formalConstant c) = 0 from logarithmicU_formalConstant c]
    exact rationalLaurentField.zero_mem
  · rcases Set.mem_insert_iff.mp ha with rfl | ha
    · change logarithmicU formalUCoordinate ∈ rationalLaurentField
      rw [logarithmicU_coordinates.1]
      exact rational_u_mem
    · have he := Set.mem_singleton_iff.mp ha
      subst a
      rw [show logarithmicUHom formalZCoordinate = 0 from logarithmicU_coordinates.2]
      exact rationalLaurentField.zero_mem

lemma logarithmicZ_rational {a : IteratedLaurent} (ha : a ∈ rationalLaurentField) :
    logarithmicZ a ∈ rationalLaurentField := by
  apply differential_closure_mem rationalLaurentGenerators logarithmicZHom logarithmicZ_mul _ ha
  intro a ha
  rcases ha with ⟨c,rfl⟩ | ha
  · rw [show logarithmicZHom (formalConstant c) = 0 from logarithmicZ_formalConstant c]
    exact rationalLaurentField.zero_mem
  · rcases Set.mem_insert_iff.mp ha with rfl | ha
    · rw [show logarithmicZHom formalUCoordinate = 0 from logarithmicZ_coordinates.1]
      exact rationalLaurentField.zero_mem
    · have he := Set.mem_singleton_iff.mp ha
      subst a
      change logarithmicZ formalZCoordinate ∈ rationalLaurentField
      rw [logarithmicZ_coordinates.2]
      exact rational_z_mem

def rationalDerivativeU : Derivation ℤ RationalLaurent RationalLaurent :=
  Derivation.mk' ({
    toFun := fun a => ⟨logarithmicU a,logarithmicU_rational a.property⟩
    map_zero' := Subtype.ext logarithmicUHom.map_zero
    map_add' := fun a b => Subtype.ext (logarithmicUHom.map_add a b)
    } : RationalLaurent →+ RationalLaurent).toIntLinearMap (by
      intro a b
      apply Subtype.ext
      exact logarithmicU_mul a b)

def rationalDerivativeZ : Derivation ℤ RationalLaurent RationalLaurent :=
  Derivation.mk' ({
    toFun := fun a => ⟨logarithmicZ a,logarithmicZ_rational a.property⟩
    map_zero' := Subtype.ext logarithmicZHom.map_zero
    map_add' := fun a b => Subtype.ext (logarithmicZHom.map_add a b)
    } : RationalLaurent →+ RationalLaurent).toIntLinearMap (by
      intro a b
      apply Subtype.ext
      exact logarithmicZ_mul a b)

lemma rational_derivatives_commute (a : RationalLaurent) :
    rationalDerivativeU (rationalDerivativeZ a) = rationalDerivativeZ (rationalDerivativeU a) := by
  apply Subtype.ext
  exact logarithmic_derivations_commute a

end HarperSquare.ProveWalk
