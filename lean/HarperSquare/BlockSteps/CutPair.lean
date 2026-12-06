import HarperSquare.RowProofs.Magnetic
import HarperSquare.RowProofs.Unitary
import HarperSquare.ProveSite.Rephasing

/-! Section 2, the diagonal-gauge paragraph before Lemma 2.2: the
reversed-basis hops, their q-step closing phases and magnetic commutation.
Lemma 2.2 Step 1 then rephases the cancelled-bond matrix to the chord path. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexConjugate
open Matrix Polynomial
namespace HarperSquare.BlockSteps

theorem cutEast_star_axial (f : Flux) : cutEast f = (blockU f 0).conjTranspose := by
  ext i j
  simp [cutEast,blockU,conjTranspose_apply,phase]

theorem cutNorth_star_axial (f : Flux) :
    cutNorth f = -(blockU f 0*blockV f 0).conjTranspose := by
  rw [conjTranspose_mul,← cutEast_star_axial,blockV_clock]
  simp only [phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
  ext i j
  simp only [Matrix.neg_apply,northClock,diagonal_conjTranspose,diagonal_mul]
  by_cases hij : i.val = (j.val+1)%f.q
  · have hp : omega f^i.val = omega f^(j.val+1) := by
      by_cases hj : j.val+1 = f.q
      · rw [hj,Nat.mod_self] at hij
        rw [hij,hj,pow_zero,(omega_primitive f).pow_eq_one]
      · have hlt : j.val+1 < f.q := by have := j.isLt; omega
        rw [Nat.mod_eq_of_lt hlt] at hij
        rw [hij]
    have hn := congrArg (fun z : ℂ => z⁻¹) hp
    have hc : star (omega f^i.val) = (omega f^i.val)⁻¹ := by
      apply RowProofs.star_eq_inv_of_norm_one
      simp [norm_pow,RowProofs.omega_norm_one]
    simp only [cutNorth,cutEast,hij,ite_true,mul_one]
    change -omega f^(-((j.val:ℤ)+1)) = -star (omega f^i.val)
    rw [hc,hn,← zpow_natCast,_root_.zpow_neg] <;> congr 2 <;> push_cast <;> ring
  · simp [cutNorth,cutEast,hij]

theorem cutEast_period (f : Flux) : (cutEast f)^f.q = 1 := by
  rw [cutEast_star_axial,← conjTranspose_pow,RowProofs.physical_u_period]
  simp [phase]

theorem cutNorth_period (f : Flux) : (cutNorth f)^f.q = -(1 : Block f) := by
  let U := blockU f 0
  let V := blockV f 0
  have hVU : V*U = (omega f)⁻¹ • (U*V) := by
    rw [RowProofs.physical_weyl,smul_smul,inv_mul_cancel₀ (omega_ne_zero f),one_smul]
  have hc : ((omega f)⁻¹)^(∑ j ∈ Finset.range f.q,j) = (-1:ℂ)^(f.q+1) := by
    rw [inv_pow,RowProofs.omega_power_sum,← inv_pow]
    norm_num
  have hprod : (U*V)^f.q = (-1:ℂ)^(f.q+1) • (1 : Block f) := by
    rw [RowProofs.skew_product_power _ _ _ hVU,hc,
      RowProofs.physical_u_period,RowProofs.physical_v_period]
    simp [phase]
  rw [cutNorth_star_axial,
    show -(blockU f 0*blockV f 0).conjTranspose =
      (-1:ℂ) • (blockU f 0*blockV f 0).conjTranspose by simp,
    _root_.smul_pow,← conjTranspose_pow]
  change (-1:ℂ)^f.q • ((U*V)^f.q).conjTranspose = _
  rw [hprod,conjTranspose_smul,conjTranspose_one,smul_smul]
  have hs : (-1:ℂ)^f.q * star ((-1:ℂ)^(f.q+1)) = -1 := by
    have hreal : (-1:ℂ)^(f.q+1) = (((-1:ℝ)^(f.q+1):ℝ):ℂ) := by norm_cast
    have hfixed : star ((-1:ℂ)^(f.q+1)) = (-1:ℂ)^(f.q+1) := by
      rw [hreal,Complex.star_def,Complex.conj_ofReal]
    rw [hfixed,pow_succ]
    have hh : (-1:ℂ)^f.q*(-1)^f.q = 1 := by rw [← mul_pow]; norm_num
    linear_combination -hh
  rw [hs,neg_one_smul]

theorem cut_weyl (f : Flux) :
    cutEast f*cutNorth f = omega f • (cutNorth f*cutEast f) := by
  let A := (blockU f 0).conjTranspose
  let B := (blockV f 0).conjTranspose
  have hstar : A*B = omega f • (B*A) := by
    have hh := congrArg (fun M : Block f => M.conjTranspose) (RowProofs.physical_weyl f 0 0)
    simp only [conjTranspose_mul,conjTranspose_smul] at hh
    have hω : star (omega f) = (omega f)⁻¹ :=
      RowProofs.star_eq_inv_of_norm_one _ (RowProofs.omega_norm_one f)
    change B*A = star (omega f) • (A*B) at hh
    rw [hω] at hh
    change B*A = (omega f)⁻¹ • (A*B) at hh
    calc
      _ = omega f • ((omega f)⁻¹ • (A*B)) := by
        rw [smul_smul,mul_inv_cancel₀ (omega_ne_zero f),one_smul]
      _ = _ := by rw [← hh]
  rw [cutEast_star_axial,cutNorth_star_axial,conjTranspose_mul]
  change A * -(B*A) = omega f • (-(B*A)*A)
  rw [mul_neg,← mul_assoc,hstar,Matrix.smul_mul]
  simp only [neg_smul,smul_neg,neg_mul,mul_assoc]

def cutHamiltonian (f : Flux) : Block f :=
  cutEast f+cutNorth f+(cutEast f).conjTranspose+(cutNorth f).conjTranspose

/-- Successive diagonal site rephasing identifies the cancelled-bond
characteristic polynomial with the open chord-path polynomial. -/
theorem cut_charpoly (f : Flux) :
    (cutHamiltonian f).charpoly = (P f).map Complex.ofRealHom := by
  obtain ⟨d,hd,hD⟩ := ProveSite.cut_rephasing f
  let D : Block f := diagonal d
  have hDD : D*D.conjTranspose = 1 := by
    dsimp only [D]
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq,one_apply_eq]
      change d i*star (d i) = 1
      have hi : d i ≠ 0 := norm_ne_zero_iff.mp (by rw [hd i]; norm_num)
      rw [RowProofs.star_eq_inv_of_norm_one _ (hd i),mul_inv_cancel₀ hi]
    · simp [hij]
  have he : (openPath f).map Complex.ofRealHom = D.conjTranspose*cutHamiltonian f*D := hD.symm
  rw [P,← Matrix.charpoly_map,he,charpoly_mul_comm,← mul_assoc,hDD,one_mul]

end HarperSquare.BlockSteps
