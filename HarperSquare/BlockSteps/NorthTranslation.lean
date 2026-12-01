import HarperSquare.RowProofs.Magnetic

/-! Section 2 setup, before Proposition 2.1: on a north Fourier wave,
the magnetic translation is the east shift with its fixed closing phase.
It advances the north label by omega, preserves the east wrap, and its
powers cycle all north labels. Appendix A.1 Step 3 uses the same conjugacy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Unitary Polynomial
namespace HarperSquare.BlockSteps

def northBlockTranslation (f : Flux) (a : ℝ) : unitaryGroup (Fin f.q) ℂ :=
  ⟨blockU f a,mem_unitaryGroup_iff'.mpr (RowProofs.physical_u_unitary f a)⟩

theorem northBlock_translation_step (f : Flux) (a b : ℝ) :
    conjStarAlgAut ℂ (Block f) (northBlockTranslation f a) (Hblock f a b) =
      Hblock f a (b+2*Real.pi*frequency f) := by
  let U := northBlockTranslation f a
  let C := conjStarAlgAut ℂ (Block f) U
  have hU : C (blockU f a) = blockU f a := by
    change (U : Block f)*(U : Block f)*star (U : Block f) = U
    rw [mul_assoc,← Unitary.coe_star,Unitary.coe_mul_star_self,mul_one]
  have hV : C (blockV f b) = omega f • blockV f b := by
    change blockU f a*blockV f b*(blockU f a).conjTranspose = _
    rw [RowProofs.physical_weyl,Matrix.smul_mul,mul_assoc,
      mul_eq_one_comm.mp (RowProofs.physical_u_unitary f a),mul_one]
  have hshift : blockV f (b+2*Real.pi*frequency f) = omega f • blockV f b := by
    rw [blockV_clock,blockV_clock,energy_phase_add,smul_smul]
    congr 1
    exact mul_comm _ _
  change C (blockU f a+blockV f b+star (blockU f a)+star (blockV f b)) = _
  simp only [map_add,map_star,hU,hV]
  change _ = blockU f a+blockV f (b+2*Real.pi*frequency f)+star (blockU f a)+
    star (blockV f (b+2*Real.pi*frequency f))
  rw [hshift]

/-- Iterating the finite unitary translation produces the printed north-label cycle. -/
theorem northBlock_translation_iterate (f : Flux) (a b : ℝ) (k : ℕ) :
    conjStarAlgAut ℂ (Block f) ((northBlockTranslation f a)^k) (Hblock f a b) =
      Hblock f a (b+(k:ℝ)*(2*Real.pi*frequency f)) := by
  induction k with
  | zero => simp [conjStarAlgAut_apply]
  | succ k ih =>
    rw [pow_succ',conjStarAlgAut_mul_apply,ih,northBlock_translation_step]
    congr 1
    push_cast
    ring

theorem unitary_conjugation_charpoly {n : ℕ} (U : unitaryGroup (Fin n) ℂ)
    (H : Matrix (Fin n) (Fin n) ℂ) :
    (conjStarAlgAut ℂ _ U H).charpoly = H.charpoly := by
  rw [conjStarAlgAut_apply,charpoly_mul_comm,← mul_assoc]
  rw [Unitary.coe_star_mul_self,one_mul]

theorem northBlock_charpoly_nat (f : Flux) (a b : ℝ) (k : ℕ) :
    (Hblock f a (b+(k:ℝ)*(2*Real.pi*frequency f))).charpoly =
      (Hblock f a b).charpoly := by
  rw [← northBlock_translation_iterate]
  exact unitary_conjugation_charpoly _ _

/-- Primitivity says that equal whole-period north wraps lie in the same
unitary translation cycle. This uses no Chambers determinant identity. -/
theorem northBlock_charpoly_same_wrap (f : Flux) (a b c : ℝ)
    (hwrap : (phase c)^f.q = (phase b)^f.q) :
    (Hblock f a c).charpoly = (Hblock f a b).charpoly := by
  letI : NeZero f.q := ⟨f.q_pos.ne'⟩
  have hb : phase b ≠ 0 := Complex.exp_ne_zero _
  have hroot : (phase c/phase b)^f.q = 1 := by
    rw [div_pow,hwrap,div_self (pow_ne_zero _ hb)]
  obtain ⟨k,hk,hphase⟩ := (omega_primitive f).eq_pow_of_pow_eq_one hroot
  have he : phase c = phase (b+(k:ℝ)*(2*Real.pi*frequency f)) := by
    rw [energy_phase_add,energy_phase_nat_mul]
    change phase c = phase b*omega f^k
    rw [hphase]
    field_simp [hb]
  have hH : Hblock f a c = Hblock f a (b+(k:ℝ)*(2*Real.pi*frequency f)) := by
    simp only [Hblock,blockV_clock]
    rw [he]
  rw [hH]
  exact northBlock_charpoly_nat f a b k

theorem northBlock_wrap_periodic_charpoly (f : Flux) (a b : ℝ) :
    (Hblock f a ((b+2*Real.pi)/f.q)).charpoly =
      (Hblock f a (b/f.q)).charpoly := by
  apply northBlock_charpoly_same_wrap
  rw [← energy_phase_nat_mul,← energy_phase_nat_mul]
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  rw [mul_div_cancel₀ _ hq,mul_div_cancel₀ _ hq,energy_phase_add]
  simp [phase,Complex.exp_two_pi_mul_I]

end HarperSquare.BlockSteps
