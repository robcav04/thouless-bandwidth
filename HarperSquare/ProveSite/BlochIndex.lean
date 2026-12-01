import HarperSquare.ProveSite.BlochBasis
import Mathlib.Logic.Equiv.Fin.Basic

/-! Proposition 2.1: identify lattice sites with a site in the magnetic
cell and the two integral Fourier frequencies of its translates. -/
noncomputable section
open scoped InnerProductSpace ENNReal
namespace HarperSquare.ProveSite

def cellIndex (f : Flux) : Lattice ≃ Fin f.q × (Fin 2 → ℤ) := by
  letI : NeZero f.q := ⟨ne_of_gt f.q_pos⟩
  exact {
    toFun := fun s => ((Int.divModEquiv f.q s.1).2,
      (finTwoArrowEquiv ℤ).symm ((Int.divModEquiv f.q s.1).1,s.2))
    invFun := fun i => ((Int.divModEquiv f.q).symm (i.2 0,i.1),i.2 1)
    left_inv := by
      intro s
      change ((Int.divModEquiv f.q).symm (Int.divModEquiv f.q s.1),s.2)=s
      exact Prod.ext ((Int.divModEquiv f.q).symm_apply_apply s.1) rfl
    right_inv := by
      intro i
      change ((Int.divModEquiv f.q ((Int.divModEquiv f.q).symm (i.2 0,i.1))).2,
        (finTwoArrowEquiv ℤ).symm
        ((Int.divModEquiv f.q ((Int.divModEquiv f.q).symm (i.2 0,i.1))).1,i.2 1))=i
      simp only [Equiv.apply_symm_apply]
      exact Prod.ext rfl ((finTwoArrowEquiv ℤ).symm_apply_apply i.2) }

theorem cellIndex_symm (f : Flux) (j : Fin f.q) (n : Fin 2 → ℤ) :
    (cellIndex f).symm (j,n)=(n 0*f.q+j.val,n 1) := rfl

theorem latticeWave_orthonormal (f : Flux) :
    Orthonormal ℂ (fun s => cellWaveL2 f.q (cellIndex f s)) :=
  (orthonormal_iff_ite.mpr (cellWave_inner f.q)).comp (cellIndex f) (cellIndex f).injective

theorem latticeWave_complete (f : Flux) :
    (Submodule.span ℂ (Set.range (fun s => cellWaveL2 f.q (cellIndex f s))))ᗮ=⊥ := by
  have hr : Set.range (fun s => cellWaveL2 f.q (cellIndex f s))=Set.range (cellWaveL2 f.q) := by
    ext v
    constructor
    · rintro ⟨s,rfl⟩; exact ⟨cellIndex f s,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨(cellIndex f).symm i,by simp⟩
  rw [hr]
  exact cellWave_complete f.q

def latticeFourierBasis (f : Flux) : HilbertBasis Lattice ℂ (BlochState f.q) :=
  HilbertBasis.mkOfOrthogonalEqBot (latticeWave_orthonormal f) (latticeWave_complete f)

@[simp] theorem latticeFourierBasis_apply (f : Flux) (s : Lattice) :
    latticeFourierBasis f s=cellWaveL2 f.q (cellIndex f s) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) s

def blochTransform (f : Flux) : LatticeState ≃ₗᵢ[ℂ] BlochState f.q :=
  (latticeFourierBasis f).repr.symm

@[simp] theorem blochTransform_single (f : Flux) (s : Lattice) :
    blochTransform f (lp.single 2 s 1)=cellWaveL2 f.q (cellIndex f s) := by
  simpa only [blochTransform,latticeFourierBasis_apply] using
    (latticeFourierBasis f).repr_symm_single s

end HarperSquare.ProveSite
