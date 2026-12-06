import HarperSquare.BlockSteps.TiedSimplicity
import HarperSquare.BlockSteps.PeriodWindings

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Unitary Polynomial Finset
namespace HarperSquare.BlockSteps

def twistedPencil {n : ℕ} (E z w : ℂ) (U V : Matrix (Fin n) (Fin n) ℂ) :=
  E • (1 : Matrix (Fin n) (Fin n) ℂ) -
    (z • U + z⁻¹ • star U + w • V + w⁻¹ • star V)

def orientedHops {n : ℕ} (E : ℂ) (U V : Matrix (Fin n) (Fin n) ℂ) :
    Fin 5 → Matrix (Fin n) (Fin n) ℂ := ![E • 1,-U,-star U,-V,-star V]

theorem twistedPencil_expansion {n : ℕ} (E z w : ℂ)
    (U V : Matrix (Fin n) (Fin n) ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    (twistedPencil (n := n) E z w U V).det =
      ∑ h : Fin n → Fin 5,
        Matrix.det (fun i j => orientedHops E U V (h j) i j) *
          z^(∑ j, eastWinding (h j))*w^(∑ j, northWinding (h j)) := by
  have he : twistedPencil (n := n) E z w U V =
      ∑ a : Fin 5, elementaryTwist z w a • orientedHops E U V a := by
    simp [Fin.sum_univ_succ,elementaryTwist,eastWinding,northWinding,orientedHops,
      twistedPencil]
    <;> module
  rw [he,determinant_twist_expansion _ z w hz hw]

theorem determinant_unitary_conjugation {n : ℕ}
    (U : unitaryGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (conjStarAlgAut ℂ _ U M).det = M.det := by
  rw [conjStarAlgAut_apply,det_mul,det_mul]
  have hu : (U : Matrix (Fin n) (Fin n) ℂ).det *
      (star (U : Matrix (Fin n) (Fin n) ℂ)).det = 1 := by
    rw [← det_mul,← Unitary.coe_star,Unitary.coe_mul_star_self,det_one]
  calc
    _ = ((U : Matrix (Fin n) (Fin n) ℂ).det *
      (star (U : Matrix (Fin n) (Fin n) ℂ)).det) * M.det := by ring
    _ = _ := by rw [hu,one_mul]

/-- Conjugation by U rotates only the elementary north twist. -/
theorem determinant_rotate_north {n : ℕ} (U V : unitaryGroup (Fin n) ℂ)
    (ω : ℂ) (hω : star ω = ω⁻¹)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ)*V = ω • ((V : Matrix (Fin n) (Fin n) ℂ)*U))
    (E z w : ℂ) :
    (twistedPencil (n := n) E z (ω*w) U V).det = (twistedPencil (n := n) E z w U V).det := by
  let C := conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  have hCU : C (U : Matrix (Fin n) (Fin n) ℂ) = U := by
    dsimp only [C,conjStarAlgAut_apply]
    rw [mul_assoc,← Unitary.coe_star,Unitary.coe_mul_star_self,mul_one]
  have hCV : C (V : Matrix (Fin n) (Fin n) ℂ) = ω • (V : Matrix (Fin n) (Fin n) ℂ) := by
    dsimp only [C,conjStarAlgAut_apply]
    rw [hUV,Matrix.smul_mul,mul_assoc,← Unitary.coe_star,
      Unitary.coe_mul_star_self,mul_one]
  have hm : C (twistedPencil (n := n) E z w U V) = twistedPencil (n := n) E z (ω*w) U V := by
    simp only [twistedPencil,map_sub,map_add,map_smul,map_one,map_star,
      hCU,hCV,star_smul,hω,smul_smul,_root_.mul_inv_rev]
    module
  rw [← hm]
  exact determinant_unitary_conjugation U _

/-- Conjugation by V* rotates only the elementary east twist. -/
theorem determinant_rotate_east {n : ℕ} (U V : unitaryGroup (Fin n) ℂ)
    (ω : ℂ) (hω : star ω = ω⁻¹)
    (hUV : (U : Matrix (Fin n) (Fin n) ℂ)*V = ω • ((V : Matrix (Fin n) (Fin n) ℂ)*U))
    (E z w : ℂ) :
    (twistedPencil (n := n) E (ω*z) w U V).det = (twistedPencil (n := n) E z w U V).det := by
  let C := conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) (star V)
  have hVunit : star (V : Matrix (Fin n) (Fin n) ℂ)*(V : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Unitary.coe_star]
    exact Unitary.coe_star_mul_self V
  have hCU : C (U : Matrix (Fin n) (Fin n) ℂ) = ω • (U : Matrix (Fin n) (Fin n) ℂ) := by
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ =>
      (star (V : Matrix (Fin n) (Fin n) ℂ))*M) hUV
    rw [Matrix.mul_smul,← mul_assoc (star (V : Matrix (Fin n) (Fin n) ℂ))
      (V : Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin n) (Fin n) ℂ),hVunit,one_mul] at hh
    simpa only [C,conjStarAlgAut_apply,Unitary.coe_star,star_star,mul_assoc] using hh
  have hCV : C (V : Matrix (Fin n) (Fin n) ℂ) = V := by
    simp only [C,conjStarAlgAut_apply,Unitary.coe_star,star_star]
    rw [hVunit,one_mul]
  have hm : C (twistedPencil (n := n) E z w U V) = twistedPencil (n := n) E (ω*z) w U V := by
    simp only [twistedPencil,map_sub,map_add,map_smul,map_one,map_star,
      hCU,hCV,star_smul,hω,smul_smul,_root_.mul_inv_rev]
    module
  rw [← hm]
  exact determinant_unitary_conjugation (star V) _

theorem determinant_twist_rotations (f : Flux) (U V : unitaryGroup (Fin f.q) ℂ)
    (hUV : (U : Block f)*V = omega f • ((V : Block f)*U))
    (E z w : ℂ) (j k : ℕ) :
    (twistedPencil (n := f.q) E (omega f^j*z) (omega f^k*w) U V).det =
      (twistedPencil (n := f.q) E z w U V).det := by
  have hω : star (omega f) = (omega f)⁻¹ := by
    simpa only [omega,Complex.star_def] using phase_conj (2*Real.pi*frequency f)
  have he (j : ℕ) (w : ℂ) :
      (twistedPencil (n := f.q) E (omega f^j*z) w U V).det =
        (twistedPencil (n := f.q) E z w U V).det := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (determinant_rotate_east U V (omega f) hω hUV E (omega f^j*z) w).trans ih
  have hn (k : ℕ) :
      (twistedPencil (n := f.q) E z (omega f^k*w) U V).det =
        (twistedPencil (n := f.q) E z w U V).det := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (determinant_rotate_north U V (omega f) hω hUV E z (omega f^k*w)).trans ih
  exact (he j _).trans (hn k)

/-- Proposition 2.1's direct determinant support calculation. The only
twist-dependent terms are the four straight q-step oriented windings. -/
theorem determinant_four_windings (f : Flux) (U V : unitaryGroup (Fin f.q) ℂ)
    (hUV : (U : Block f)*V = omega f • ((V : Block f)*U))
    (E z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    (twistedPencil (n := f.q) E z w U V).det - (twistedPencil (n := f.q) E 1 1 U V).det =
      (- (U : Block f)).det*(z^f.q-1) +
      (-star (U : Block f)).det*(z^(-(f.q:ℤ))-1) +
      (- (V : Block f)).det*(w^f.q-1) +
      (-star (V : Block f)).det*(w^(-(f.q:ℤ))-1) := by
  let A := orientedHops E (U : Block f) (V : Block f)
  let a : (Fin f.q → Fin 5) → ℤ := fun h => ∑ j, eastWinding (h j)
  let b : (Fin f.q → Fin 5) → ℤ := fun h => ∑ j, northWinding (h j)
  let c : (Fin f.q → Fin 5) → ℂ := fun h => Matrix.det (fun i j => A (h j) i j)
  have hexp (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
      (twistedPencil (n := f.q) E z w U V).det = ∑ h, c h*z^(a h)*w^(b h) :=
    twistedPencil_expansion (n := f.q) E z w U V hz hw
  have hfilter (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
      (twistedPencil (n := f.q) E z w U V).det =
        ∑ h, c h*z^(a h)*w^(b h)*windingFilter f (a h)*windingFilter f (b h) := by
    rw [hexp z w hz hw]
    apply invariant_expansion_filter
    intro j k
    rw [← hexp _ _ (mul_ne_zero (pow_ne_zero _ (omega_ne_zero f)) hz)
      (mul_ne_zero (pow_ne_zero _ (omega_ne_zero f)) hw),← hexp z w hz hw]
    exact determinant_twist_rotations f U V hUV E z w j k
  rw [hfilter z w hz hw,hfilter 1 1 one_ne_zero one_ne_zero]
  simp only [_root_.one_zpow,mul_one]
  have hc1 : c (fun _ => 1) = (-(U : Block f)).det := by
    congr 1
  have hc2 : c (fun _ => 2) = (-star (U : Block f)).det := by
    congr 1
  have hc3 : c (fun _ => 3) = (-(V : Block f)).det := by
    congr 1
  have hc4 : c (fun _ => 4) = (-star (V : Block f)).det := by
    congr 1
  have hh := filtered_twist_difference f c z w
  rw [hc1,hc2,hc3,hc4] at hh
  exact hh

end HarperSquare.BlockSteps

