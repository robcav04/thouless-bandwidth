import HarperSquare.RowProofs.Spectral
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Matrix Module
namespace HarperSquare.RowProofs

theorem unitary_root_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.conjTranspose*A=1) (z : ℂ)
    (hz : A.charpoly.eval z=0) : ‖z‖=1 := by
  obtain ⟨v,hv,hn⟩ := normalized_eigenvector A z hz
  have hp := unitary_pairing A hA v v
  rw [hv] at hp
  simp only [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,hn,mul_one] at hp
  rw [mul_comm,norm_square_complex] at hp
  have hh : ‖z‖^2=1 := by exact_mod_cast hp
  nlinarith [norm_nonneg z]

theorem unitary_no_chain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.conjTranspose*A=1) (z : ℂ) (hz : ‖z‖=1)
    (v : ι → ℂ) (he : A.mulVec (A.mulVec v-z • v)=z • (A.mulVec v-z • v)) :
    A.mulVec v-z • v=0 := by
  let w := A.mulVec v-z • v
  have hw : A.mulVec w=z • w := he
  have hv : A.mulVec v=z • v+w := by simp [w]
  have hn : z ≠ 0 := by intro h; simpa [h] using hz
  have hc : star z*z=1 := by rw [star_eq_inv_of_norm_one z hz,inv_mul_cancel₀ hn]
  have hp := unitary_pairing A hA w v
  rw [hw,hv] at hp
  simp only [star_smul,smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul] at hp
  have hzero : star z*dotProduct (star w) w=0 := by
    linear_combination hp-(dotProduct (star w) v)*(hc)
  have hww : dotProduct (star w) w=0 :=
    (mul_eq_zero.mp hzero).resolve_left (by simpa using star_ne_zero.mpr hn)
  have hx : inner ℂ (WithLp.toLp 2 w : EuclideanSpace ℂ ι) (WithLp.toLp 2 w)=0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct w (star w)=0
    rwa [dotProduct_comm]
  have hh := congrArg WithLp.ofLp (inner_self_eq_zero.mp hx)
  exact hh

theorem unitary_maxGenEigenspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.conjTranspose*A=1) (z : ℂ) (hz : ‖z‖=1) :
    Module.End.maxGenEigenspace A.toLin' z=Module.End.eigenspace A.toLin' z := by
  let F : Module.End ℂ (ι → ℂ) := A.toLin'-z • 1
  have hpow : ∀ n : ℕ, ∀ v, (F^n) v=0 → F v=0 := by
    intro n
    induction n with
    | zero => intro v hv; simpa using congrArg F hv
    | succ n ih =>
      intro v hv
      have hh : F (F v)=0 := ih (F v) (by simpa only [pow_succ,Module.End.mul_apply] using hv)
      change A.mulVec (A.mulVec v-z • v)-z • (A.mulVec v-z • v)=0 at hh
      exact unitary_no_chain A hA z hz v (sub_eq_zero.mp hh)
  apply le_antisymm
  · intro v hv
    obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace A.toLin' z v).mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    exact sub_eq_zero.mp (hpow n v hn)
  · exact Module.End.eigenspace_le_maxGenEigenspace

theorem unitary_rootMultiplicity_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.conjTranspose*A=1) (z : ℂ)
    (hz : A.charpoly.eval z=0)
    (hdim : Module.finrank ℂ (Module.End.eigenspace A.toLin' z) ≤ 1) :
    A.charpoly.rootMultiplicity z ≤ 1 := by
  rw [← Matrix.charpoly_toLin',← LinearMap.finrank_maxGenEigenspace_eq,
    unitary_maxGenEigenspace A hA z (unitary_root_norm A hA z hz)]
  exact hdim

theorem root_count_of_multiplicity {P : Polynomial ℂ} (hP : P ≠ 0)
    (h : ∀ z, P.eval z=0 → P.rootMultiplicity z ≤ 1) :
    P.roots.toFinset.card=P.natDegree := by
  have hn : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [Polynomial.count_roots]
    by_cases hz : P.eval z=0
    · exact h z hz
    · simp [Polynomial.rootMultiplicity_eq_zero hz]
  rw [Multiset.toFinset_card_of_nodup hn]
  exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm

end HarperSquare.RowProofs
