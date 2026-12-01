import HarperSquare.EnergyFormal
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
open scoped LaurentPolynomial
open Matrix Polynomial
namespace HarperSquare

def energyCellShift (n : ℤ) : Module.End ℂ Amplitudes where
  toFun v s := v (s.1+n,s.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def energyRowShift (n : ℤ) : Module.End ℂ Amplitudes where
  toFun v s := v (s.1,s.2+n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def energyCellRep : Multiplicative ℤ →* Module.End ℂ Amplitudes where
  toFun n := energyCellShift n.toAdd
  map_one' := by ext v s; simp [energyCellShift]
  map_mul' n m := by
    ext v s
    change v (s.1+(n.toAdd+m.toAdd),s.2)=v ((s.1+n.toAdd)+m.toAdd,s.2)
    rw [add_assoc]

def energyRowRep : Multiplicative ℤ →* Module.End ℂ Amplitudes where
  toFun n := energyRowShift n.toAdd
  map_one' := by ext v s; simp [energyRowShift]
  map_mul' n m := by
    ext v s
    change v (s.1,s.2+(n.toAdd+m.toAdd))=v (s.1,(s.2+n.toAdd)+m.toAdd)
    rw [add_assoc]

def energyInnerAction : LaurentPolynomial ℂ →ₐ[ℂ] Module.End ℂ Amplitudes :=
  AddMonoidAlgebra.lift ℂ (Module.End ℂ Amplitudes) ℤ energyCellRep

theorem energyInnerAction_commutes (r : LaurentPolynomial ℂ) (n : Multiplicative ℤ) :
    Commute (energyInnerAction r) (energyRowRep n) := by
  refine r.induction_on' (fun p q hp hq => ?_) (fun k c => ?_)
  · rw [map_add]
    exact hp.add_left hq
  · rw [← LaurentPolynomial.single_eq_C_mul_T]
    change Commute (AddMonoidAlgebra.lift ℂ (Module.End ℂ Amplitudes) ℤ
      energyCellRep (.single k c)) (energyRowRep n)
    rw [AddMonoidAlgebra.lift_single]
    ext v s
    rfl

def energyFormalAction : EnergyLaurent →ₐ[ℂ] Module.End ℂ Amplitudes :=
  AddMonoidAlgebra.liftNCAlgHom energyInnerAction energyRowRep energyInnerAction_commutes

theorem energyInnerAction_monomial (c : ℂ) (n : ℤ) :
    energyInnerAction (LaurentPolynomial.C c*LaurentPolynomial.T n)=c • energyCellShift n := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact AddMonoidAlgebra.lift_single energyCellRep n c

theorem energyFormalAction_monomial (r : LaurentPolynomial ℂ) (n : ℤ) :
    energyFormalAction (LaurentPolynomial.C r*LaurentPolynomial.T n)=
      energyInnerAction r*energyRowShift n := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change AddMonoidAlgebra.liftNCRingHom energyInnerAction.toRingHom energyRowRep
    energyInnerAction_commutes (.single n r)=_
  exact AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _

theorem energyInnerAction_T (n : ℤ) :
    energyInnerAction (LaurentPolynomial.T n)=energyCellShift n := by
  simpa only [map_one,one_mul,one_smul] using energyInnerAction_monomial 1 n

theorem energyFormalAction_C (r : LaurentPolynomial ℂ) :
    energyFormalAction (LaurentPolynomial.C r)=energyInnerAction r := by
  have hz : energyRowShift 0=1 := by ext v s; simp [energyRowShift]
  simpa only [LaurentPolynomial.T_zero,mul_one,hz] using energyFormalAction_monomial r 0

theorem energyFormalAction_T (n : ℤ) :
    energyFormalAction (LaurentPolynomial.T n)=energyRowShift n := by
  simpa only [map_one,one_mul] using energyFormalAction_monomial 1 n

@[simp] theorem energyFormalAction_east : energyFormalAction energyEastWrap=energyCellShift 1 := by
  rw [energyEastWrap,energyFormalAction_C,energyInnerAction_T]

@[simp] theorem energyFormalAction_west : energyFormalAction energyWestWrap=energyCellShift (-1) := by
  rw [energyWestWrap,energyFormalAction_C,energyInnerAction_T]

@[simp] theorem energyFormalAction_north : energyFormalAction energyNorthStep=energyRowShift 1 := by
  exact energyFormalAction_T 1

@[simp] theorem energyFormalAction_south : energyFormalAction energySouthStep=energyRowShift (-1) := by
  exact energyFormalAction_T (-1)

def energyMatrixAction (f : Flux) : Matrix (Fin f.q) (Fin f.q) EnergyLaurent →ₐ[ℂ]
    Module.End ℂ (Fin f.q → Amplitudes) :=
  (endVecAlgEquivMatrixEnd (Fin f.q) ℂ ℂ Amplitudes).symm.toAlgHom.comp
    energyFormalAction.mapMatrix

theorem energyMatrixAction_apply (f : Flux) (M : Matrix (Fin f.q) (Fin f.q) EnergyLaurent)
    (v : Fin f.q → Amplitudes) (i : Fin f.q) :
    energyMatrixAction f M v i=∑ j, energyFormalAction (M i j) (v j) := rfl

def energyCellEncode (f : Flux) : Amplitudes →ₗ[ℂ] (Fin f.q → Amplitudes) where
  toFun v j s := v ((f.q:ℤ)*s.1+j.val,s.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Grouping by the east residue loses no lattice amplitude. -/
theorem energyCellEncode_injective (f : Flux) : Function.Injective (energyCellEncode f) := by
  intro v w h
  ext s
  have hq : (0:ℤ)<f.q := by exact_mod_cast f.q_pos
  have hn : 0 ≤ s.1%(f.q:ℤ) := Int.emod_nonneg _ (by omega)
  have hl : s.1%(f.q:ℤ)<f.q := Int.emod_lt_of_pos _ hq
  let j : Fin f.q := ⟨(s.1%(f.q:ℤ)).toNat, by omega⟩
  have he := congrFun (congrFun h j) (s.1/(f.q:ℤ),s.2)
  change v ((f.q:ℤ)*(s.1/(f.q:ℤ))+(j.val:ℤ),s.2)=
    w ((f.q:ℤ)*(s.1/(f.q:ℤ))+(j.val:ℤ),s.2) at he
  have hj : (j.val:ℤ)=s.1%(f.q:ℤ) := Int.toNat_of_nonneg hn
  rw [hj,Int.mul_ediv_add_emod] at he
  exact he

end HarperSquare
