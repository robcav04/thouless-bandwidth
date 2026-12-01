import HarperSquare.EnergyHyperbolic
import HarperSquare.EnergyPeriodic.PeriodicSpectrum
import HarperSquare.EnergyPeriodic.Fibre
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

noncomputable section
open scoped ComplexConjugate
open Matrix Polynomial Set
namespace HarperSquare

theorem phase_conj (a : ℝ) : conj (phase a) = (phase a)⁻¹ := by
  rw [phase, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp

/-- Forward entries include the east seam, including coincident neighbours at period two. -/
theorem blockU_rightHop (f : Flux) (hq : 2 ≤ f.q) (a : ℝ) (j m : Fin f.q) :
    blockU f a j m = AubryAndre.Fibre.rightHop f.q hq (phase a) (Pi.single m 1) j := by
  by_cases hj : j.val+1 < f.q
  · simp [blockU, AubryAndre.Fibre.rightHop, hj, Nat.mod_eq_of_lt hj,
      ne_of_lt hj, Pi.single_apply, Fin.ext_iff, eq_comm]
  · have he : j.val+1 = f.q := by omega
    simp [blockU, AubryAndre.Fibre.rightHop, hj, he, AubryAndre.Fibre.firstSite,
      Pi.single_apply, Fin.ext_iff, eq_comm]

/-- The conjugate forward hop is the backward hop with inverse seam multiplier. -/
theorem blockU_leftHop (f : Flux) (hq : 2 ≤ f.q) (a : ℝ) (j m : Fin f.q) :
    (blockU f a).conjTranspose j m =
      AubryAndre.Fibre.leftHop f.q hq (phase a) (Pi.single m 1) j := by
  simp only [conjTranspose_apply]
  by_cases hm : m.val+1 = f.q
  · have hmod : (m.val+1)%f.q = 0 := by simp [hm]
    by_cases hj : 0 < j.val
    · have hj0 : j.val ≠ 0 := by omega
      have hne : j.val-1 ≠ m.val := by omega
      simp [blockU, hmod, hj0, AubryAndre.Fibre.leftHop, hj, Pi.single_apply,
        Fin.ext_iff, hne, Ne.symm hne]
    · have hj0 : j.val = 0 := by omega
      have hmval : m.val = f.q-1 := by omega
      rw [show blockU f a m j = phase a by simp [blockU, hmod, hj0, hm], Complex.star_def,
        phase_conj]
      simp [AubryAndre.Fibre.leftHop, hj, Pi.single_apply,
        AubryAndre.Fibre.lastSite, Fin.ext_iff, hmval]
  · have hmlt : m.val+1 < f.q := by omega
    rw [show blockU f a m j = if j.val = m.val+1 then 1 else 0 by
      simp [blockU, Nat.mod_eq_of_lt hmlt, hm]]
    by_cases hj : 0 < j.val
    · have he : j.val = m.val+1 ↔ j.val-1 = m.val := by omega
      simp [AubryAndre.Fibre.leftHop, hj, Pi.single_apply, Fin.ext_iff, he, eq_comm]
    · have hj0 : j.val = 0 := by omega
      have hmval : m.val ≠ f.q-1 := by omega
      simp [hj0, AubryAndre.Fibre.leftHop, hj, Pi.single_apply,
        AubryAndre.Fibre.lastSite, Fin.ext_iff, hmval, Ne.symm hmval]

theorem blockV_real_diagonal (f : Flux) (b : ℝ) :
    blockV f b + (blockV f b).conjTranspose =
      Matrix.diagonal (fun j : Fin f.q =>
        (AubryAndre.potential (frequency f) 1 (b/(2*Real.pi)) j.val : ℂ)) := by
  rw [blockV, diagonal_conjTranspose, diagonal_add]
  congr 1
  funext j
  change phase _ + conj (phase _) = _
  rw [phase_conj, phase_pair]
  simp only [AubryAndre.potential, mul_one, Complex.ofReal_mul]
  congr 2
  norm_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- The magnetic block `Hblock` is the finite periodic recurrence fibre. -/
theorem Hblock_eq_periodic_fibre (f : Flux) (hq : 2 ≤ f.q) (a b : ℝ) :
    Hblock f a b = AubryAndre.Fibre.fibreMatrix
      (fun n => (AubryAndre.potential (frequency f) 1 (b/(2*Real.pi)) n : ℂ))
      f.q hq (phase a) := by
  have hV := blockV_real_diagonal f b
  have heq : Hblock f a b = blockU f a + (blockU f a).conjTranspose +
      (blockV f b + (blockV f b).conjTranspose) := by unfold Hblock; abel
  rw [heq, hV]
  ext j m
  simp only [Matrix.add_apply, blockU_rightHop f hq, blockU_leftHop f hq,
    AubryAndre.Fibre.fibreMatrix, LinearMap.toMatrix'_apply,
    AubryAndre.Fibre.fibreMap, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  simp [diagonal_apply, Pi.single_apply, mul_ite, eq_comm]

/-- Characteristic roots are precisely nonzero eigenvectors of the matrix. -/
theorem charpoly_root_iff_eigenvector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (E : ℂ) :
    M.charpoly.eval E = 0 ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = E • v := by
  rw [eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  have hd (v : Fin n → ℂ) : (Matrix.diagonal fun _ : Fin n => E) *ᵥ v = E • v := by
    ext i
    simp [mulVec_diagonal]
  simp only [sub_mulVec, scalar_apply, hd, sub_eq_zero, eq_comm]

/-- The north momentum in radians agrees with the turns convention of the bounded operator. -/
theorem potential_radian (f : Flux) (b : ℝ) (n : ℤ) :
    AubryAndre.potential (frequency f) 1 (b/(2*Real.pi)) n =
      2*Real.cos (2*Real.pi*frequency f*n+b) := by
  unfold AubryAndre.potential
  have he : 2*Real.pi*(frequency f*n+b/(2*Real.pi)) =
      2*Real.pi*frequency f*n+b := by
    field_simp [Real.pi_ne_zero]
  simpa only [mul_one] using congrArg (fun t => 2*Real.cos t) he

theorem harper_potential_periodic (f : Flux) (b : ℝ) :
    ∀ n : ℤ, AubryAndre.potential (frequency f) 1 (b/(2*Real.pi)) (n+f.q) =
      AubryAndre.potential (frequency f) 1 (b/(2*Real.pi)) n := by
  intro n
  simpa [AubryAndre.potential, AubryAndre.Transfer.potential, frequency] using
    AubryAndre.Periodic.potential_rational_periodic 1 (b/(2*Real.pi)) (f.p:ℤ) f.q
      (Nat.ne_of_gt f.q_pos) n

/-- The fibre characteristic equation is exactly the periodic transfer multiplier equation. -/
theorem Hblock_root_iff_discriminant (f : Flux) (a b E : ℝ) :
    (Hblock f a b).charpoly.eval (E:ℂ) = 0 ↔
      AubryAndre.Periodic.discriminant (E:ℂ)
        (fun n => (AubryAndre.potential (frequency f) 1 (b/(2*Real.pi)) n : ℂ)) f.q =
          (2*Real.cos a : ℝ) := by
  by_cases hq : f.q = 1
  · cases f with
    | mk p q hpos hred hlt =>
      simp only at hq
      subst q
      have hp : p = 0 := by omega
      subst p
      simp only [eval_charpoly, scalar_apply, Matrix.det_unique, Fin.default_eq_zero,
        Matrix.sub_apply, Matrix.diagonal_apply_eq, Hblock, Matrix.add_apply, blockU, Fin.val_zero,
        Nat.zero_add, Nat.mod_one, ite_true, blockV, frequency, Nat.cast_zero,
        zero_div, mul_zero, zero_add, conjTranspose_apply, phase_conj,
        AubryAndre.Periodic.discriminant, AubryAndre.Periodic.monodromy,
        AubryAndre.Transfer.blockProduct, AubryAndre.Transfer.oneStep,
        Matrix.mul_one, Matrix.trace_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hb := potential_radian (Flux.mk 0 1 hpos hred hlt) b 0
      simp only [frequency, Nat.cast_zero, Int.cast_zero, zero_div, mul_zero, zero_add] at hb
      rw [hb]
      have ha := phase_pair a
      have hb' := phase_pair b
      simp only [mul_zero, zero_add, add_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.star_def, phase_conj]
      constructor
      · intro h
        linear_combination h + ha + hb'
      · intro h
        linear_combination h - ha - hb'
  · have hq2 : 2 ≤ f.q := by have := f.q_pos; omega
    rw [Hblock_eq_periodic_fibre f hq2, charpoly_root_iff_eigenvector]
    exact AubryAndre.Fibre.fibre_eigenvalue_iff_discriminant _ _ f.q hq2 a
      (fun n => congrArg Complex.ofReal (harper_potential_periodic f b n))

/-- Real discriminants in the interval [-2,2] are exactly the unit-phase trace levels. -/
theorem real_discriminant_phase (d : ℂ) (hd : d.im = 0) :
    |d.re| ≤ 2 ↔ ∃ a : ℝ, d = (2*Real.cos a : ℝ) := by
  constructor
  · intro h
    have hmem : d.re/2 ∈ Icc (-1:ℝ) 1 := by
      rcases abs_le.mp h with ⟨hlo, hhi⟩
      constructor <;> linarith
    obtain ⟨a, ha, hcos⟩ := Real.surjOn_cos hmem
    refine ⟨a, Complex.ext ?_ ?_⟩
    · simp only [Complex.ofReal_re]
      linarith
    · simpa using hd
  · rintro ⟨a, rfl⟩
    simp only [Complex.ofReal_re, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [Real.abs_cos_le_one a]

/-- Floquet decomposition for each fixed north Fourier label, including period one. -/
theorem harper_fibre_spectrum (f : Flux) (b E : ℝ) :
    (E:ℂ) ∈ spectrum ℂ (harperOperator f b) ↔
      ∃ a : ℝ, (Hblock f a b).charpoly.eval (E:ℂ) = 0 := by
  change E ∈ AubryAndre.realSpectrum (frequency f) 1 (b/(2*Real.pi)) ↔ _
  rw [AubryAndre.realSpectrum_eq_discriminant_strip _ _ _ f.q f.q_pos
    (harper_potential_periodic f b)]
  change |(_ : ℂ).re| ≤ 2 ↔ _
  rw [real_discriminant_phase _ (AubryAndre.Periodic.discriminant_im_zero _ _ _)]
  simp_rw [Hblock_root_iff_discriminant]

/-- The full real spectrum is the union over the north Fourier label and east seam phase. -/
theorem energy_bloch_union (f : Flux) :
    fullSpectrum f = {E : ℝ | ∃ a b : ℝ, (Hblock f a b).charpoly.eval (E:ℂ) = 0} := by
  ext E
  change (∃ b, (E:ℂ) ∈ spectrum ℂ (harperOperator f b)) ↔ _
  simp_rw [harper_fibre_spectrum]
  exact exists_comm

/-- The two physical wrap phases fill precisely the interval [-4,4]. -/
theorem energy_spectrum_of_chambers (f : Flux)
    (hch : ∀ a b E : ℝ, (Hblock f a b).charpoly.eval (E:ℂ) =
      (((P f).eval E:ℝ):ℂ)-phase a-(phase a)⁻¹-
        phase ((f.q:ℝ)*b)-(phase ((f.q:ℝ)*b))⁻¹) :
    fullSpectrum f = {E | |(P f).eval E| ≤ 4} := by
  have hroot (a b E : ℝ) : (Hblock f a b).charpoly.eval (E:ℂ)=0 ↔
      (P f).eval E=2*Real.cos a+2*Real.cos ((f.q:ℝ)*b) := by
    have heq : (Hblock f a b).charpoly.eval (E:ℂ) =
        (((P f).eval E-2*Real.cos a-2*Real.cos ((f.q:ℝ)*b):ℝ):ℂ) := by
      rw [hch]
      have ha := phase_pair a
      have hb := phase_pair ((f.q:ℝ)*b)
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination -ha-hb
    rw [heq, Complex.ofReal_eq_zero]
    constructor <;> intro h <;> linarith
  rw [energy_bloch_union]
  ext E
  change (∃ a b, _) ↔ |(P f).eval E| ≤ 4
  simp_rw [hroot]
  constructor
  · rintro ⟨a,b,h⟩
    rw [h]
    apply abs_le.mpr
    constructor <;> nlinarith [Real.neg_one_le_cos a, Real.cos_le_one a,
      Real.neg_one_le_cos ((f.q:ℝ)*b), Real.cos_le_one ((f.q:ℝ)*b)]
  · intro h
    have hm : (P f).eval E/4 ∈ Set.Icc (-1:ℝ) 1 := by
      rcases abs_le.mp h with ⟨hlo,hhi⟩
      constructor <;> linarith
    obtain ⟨a,ha,hcos⟩ := Real.surjOn_cos hm
    refine ⟨a,a/f.q,?_⟩
    rw [mul_div_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt f.q_pos), hcos]
    ring

end HarperSquare
