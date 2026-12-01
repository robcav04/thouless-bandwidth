import HarperSquare.BlockSteps.CutPair
import HarperSquare.BlockSteps.CyclicRepresentation
import HarperSquare.BlockSteps.ElementaryTwists
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Module Polynomial
namespace HarperSquare.BlockSteps

/-- Section 2: apply the printed cyclic representation argument to the
diagonal cut pair. Its east wrap is 1 and its north wrap is -1. -/
theorem opposite_axial_cut (f : Flux) :
    ∃ b : ℝ, phase ((f.q:ℝ)*b) = -1 ∧
      (Hblock f 0 b).charpoly = (P f).map Complex.ofRealHom ∧
      ∃ F : Block f, F.conjTranspose*F = 1 ∧
        F.conjTranspose*cutHamiltonian f*F = Hblock f 0 b := by
  letI : Nonempty (Fin f.q) := ⟨⟨0,f.q_pos⟩⟩
  let U : unitaryGroup (Fin f.q) ℂ :=
    ⟨cutEast f,mem_unitaryGroup_iff'.mpr (RowProofs.cutEast_unitary f)⟩
  let V : unitaryGroup (Fin f.q) ℂ :=
    ⟨cutNorth f,mem_unitaryGroup_iff'.mpr (RowProofs.cutNorth_unitary f)⟩
  obtain ⟨ζ,hζ⟩ := Module.End.exists_eigenvalue (V : Block f).toLin'
  obtain ⟨v,hv⟩ := hζ.exists_hasEigenvector
  have heig : (V : Block f)*ᵥv = ζ • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hroot : (V : Block f).charpoly.eval ζ = 0 :=
    (charpoly_root_iff_eigenvector (V : Block f) ζ).mpr ⟨v,hv.2,heig⟩
  obtain ⟨v,heig,hnorm⟩ := RowProofs.normalized_eigenvector (V : Block f) ζ hroot
  have hv0 : v ≠ 0 := by intro hh; simp [hh] at hnorm
  have hpow (j : ℕ) : (V : Block f)^j *ᵥ v = ζ^j • v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,heig,smul_smul,pow_succ]
  have hζq : ζ^f.q = -1 := by
    have hh := hpow f.q
    change (cutNorth f)^f.q *ᵥv = ζ^f.q • v at hh
    rw [cutNorth_period,neg_mulVec,one_mulVec] at hh
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv0
    have hj' : v j ≠ 0 := by simpa using hj
    apply mul_right_cancel₀ hj'
    have hh' := congrFun hh j
    simpa only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul] using hh'.symm
  have hn : ‖ζ‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) f.q_pos.ne').mp
    rw [← norm_pow,hζq]
    simp
  let b := Complex.arg ζ
  have hb : phase b = ζ := by
    simpa only [hn,Complex.ofReal_one,one_mul,phase,b] using Complex.norm_mul_exp_arg_mul_I ζ
  have hUV : (U : Block f)*V = omega f • ((V : Block f)*U) := cut_weyl f
  have hperiod : (U : Block f)^f.q = phase 0 • 1 := by simpa [U,phase] using cutEast_period f
  obtain ⟨F,hF,hU,hV,hframe⟩ := cyclic_basis_matrix f U V hUV 0 b hperiod v hv0
    (by simpa only [hb] using heig)
  have hUs := star_intertwine _ _ F (RowProofs.cutEast_unitary f)
    (mul_eq_one_comm.mp (RowProofs.physical_u_unitary f 0)) hU
  have hVs := star_intertwine _ _ F (RowProofs.cutNorth_unitary f)
    (mul_eq_one_comm.mp (RowProofs.physical_v_unitary f b)) hV
  have hH : cutHamiltonian f*F = F*Hblock f 0 b := by
    simp only [cutHamiltonian,Hblock,add_mul,mul_add]
    change (U : Block f)*F + (V : Block f)*F + star (U : Block f)*F +
      star (V : Block f)*F = _
    rw [hU,hV,hUs,hVs]
    rfl
  have hFi : F*F⁻¹ = 1 := Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr hF)
  have hiF : F⁻¹*F = 1 := Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hF)
  have hchar : (cutHamiltonian f).charpoly = (Hblock f 0 b).charpoly := by
    calc
      _ = (cutHamiltonian f*F*F⁻¹).charpoly := by rw [mul_assoc,hFi,mul_one]
      _ = (F*Hblock f 0 b*F⁻¹).charpoly := by rw [hH]
      _ = _ := by rw [charpoly_mul_comm,← mul_assoc,hiF,one_mul]
  have hunit : F.conjTranspose*F = 1 :=
    cyclic_basis_unitary f U V hUV b v (by simpa only [hb] using heig) hnorm F hframe
  refine ⟨b,?_,hchar.symm.trans (cut_charpoly f),F,hunit,?_⟩
  · rw [energy_phase_nat_mul,hb,hζq]
  · rw [mul_assoc,hH,← mul_assoc,hunit,one_mul]

end HarperSquare.BlockSteps
