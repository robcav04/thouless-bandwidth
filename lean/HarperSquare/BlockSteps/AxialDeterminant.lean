import HarperSquare.BlockSteps.ElementaryTwists
import HarperSquare.BlockSteps.StraightCycles

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Polynomial
namespace HarperSquare.BlockSteps

/-- Proposition 2.1, first two paragraphs, before identifying the
wrap-independent polynomial by the diagonal model. -/
theorem axial_determinant_constant (f : Flux) (a b : ℝ) (E : ℂ) :
    (Hblock f a b).charpoly.eval E =
      (Hblock f 0 0).charpoly.eval E + 4 - phase a - (phase a)⁻¹ -
        phase ((f.q:ℝ)*b) - (phase ((f.q:ℝ)*b))⁻¹ := by
  let U : unitaryGroup (Fin f.q) ℂ :=
    ⟨blockU f 0,mem_unitaryGroup_iff'.mpr (RowProofs.physical_u_unitary f 0)⟩
  let V : unitaryGroup (Fin f.q) ℂ :=
    ⟨blockV f 0,mem_unitaryGroup_iff'.mpr (RowProofs.physical_v_unitary f 0)⟩
  let z := phase (a/f.q)
  let w := phase b
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hUV : (U : Block f)*V = omega f • ((V : Block f)*U) :=
    RowProofs.physical_weyl f 0 0
  have hfour := determinant_four_windings f U V hUV E z w hz hw
  have hU : (- (U : Block f)).det = -1 := by simpa [U,phase] using horizontal_cycle f 0
  have hV : (- (V : Block f)).det = -1 := by simpa [V,phase] using vertical_cycle f 0
  have hUs : (-star (U : Block f)).det = -1 := by
    rw [← star_neg]
    change ((-(U : Block f)).conjTranspose).det = -1
    rw [det_conjTranspose,hU]
    simp
  have hVs : (-star (V : Block f)).det = -1 := by
    rw [← star_neg]
    change ((-(V : Block f)).conjTranspose).det = -1
    rw [det_conjTranspose,hV]
    simp
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hzq : z^f.q = phase a := by
    rw [← energy_phase_nat_mul]
    congr 1
    exact mul_div_cancel₀ a hq
  have hwq : w^f.q = phase ((f.q:ℝ)*b) := (energy_phase_nat_mul b f.q).symm
  rw [hU,hUs,hV,hVs,_root_.zpow_neg,zpow_natCast,hzq,_root_.zpow_neg,zpow_natCast,hwq] at hfour
  rw [elementary_twists_block f a b E,elementary_twists_block f 0 0 E]
  simp only [div_zero,zero_div,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero] at *
  change (twistedPencil (n := f.q) E z w U V).det =
    (twistedPencil (n := f.q) E 1 1 U V).det + 4 - phase a - (phase a)⁻¹ -
      phase ((f.q:ℝ)*b) - (phase ((f.q:ℝ)*b))⁻¹
  dsimp only [phase] at *
  linear_combination hfour

end HarperSquare.BlockSteps
