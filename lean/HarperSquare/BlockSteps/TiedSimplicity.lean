import HarperSquare.BlockSteps.DeterminantDerivative
import HarperSquare.EnergyBloch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ComplexConjugate
open Matrix Polynomial Set Filter Unitary
namespace HarperSquare.BlockSteps

/-- Proposition 2.1: diagonalise the Hermitian matrix at the fixed phase.
A repeated root kills every cofactor in that fixed eigenbasis. Jacobi's
formula therefore gives zero derivative for every differentiable perturbation. -/
theorem hermitian_double_root_phase_derivative {n : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℂ) (x : ℝ) (E : ℂ)
    (hM : (M x).IsHermitian)
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x)
    (hroot : (M x).charpoly.eval E = 0)
    (hdouble : (M x).charpoly.derivative.eval E = 0) :
    HasDerivAt (fun y => (E • (1 : Matrix (Fin n) (Fin n) ℂ)-M y).det) 0 x := by
  let U := star hM.eigenvectorUnitary
  let C := conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  let A : ℝ → Matrix (Fin n) (Fin n) ℂ := fun y => C (E • 1-M y)
  let v : Fin n → ℂ := fun i => (hM.eigenvalues i : ℂ)
  have hdiag : A x = diagonal (fun i => E-v i) := by
    simp only [A,C,map_sub,map_smul,map_one]
    rw [show conjStarAlgAut ℂ _ U (M x) = diagonal v from
      hM.conjStarAlgAut_star_eigenvectorUnitary]
    simp only [smul_one_eq_diagonal,diagonal_sub,v,Pi.sub_apply]
  have hp : ∏ i, (E-v i) = 0 := by
    rw [hM.charpoly_eq,eval_prod] at hroot
    simpa [v] using hroot
  have hp' : (∑ i, ∏ j ∈ Finset.univ.erase i, (E-v j)) = 0 := by
    rw [hM.charpoly_eq,derivative_prod_finset] at hdouble
    simpa [v,eval_finsetSum,eval_prod] using hdouble
  have hdA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x := by
    intro i j
    dsimp only [A,C,conjStarAlgAut_apply,Matrix.mul_apply,Matrix.sub_apply,
      Matrix.smul_apply]
    fun_prop (disch := exact hd _ _)
  have hh := det_hasDerivAt_zero_of_diagonal A x _ hdiag
    (erased_products_of_double_root v E hp hp') hdA
  have heq (y : ℝ) : (A y).det = (E • (1 : Matrix (Fin n) (Fin n) ℂ)-M y).det := by
    dsimp only [A,C,conjStarAlgAut_apply]
    rw [det_mul,det_mul]
    have hu : (U : Matrix (Fin n) (Fin n) ℂ).det *
        (star (U : Matrix (Fin n) (Fin n) ℂ)).det = 1 := by
      rw [← det_mul,← Unitary.coe_star,Unitary.coe_mul_star_self,det_one]
    calc
      _ = ((U : Matrix (Fin n) (Fin n) ℂ).det *
        (star (U : Matrix (Fin n) (Fin n) ℂ)).det) *
          (E • (1 : Matrix (Fin n) (Fin n) ℂ)-M y).det := by ring
      _ = _ := by rw [hu,one_mul]
  simpa only [heq] using hh

/-- Proposition 2.1, final paragraph: the tied determinant has phase
derivative 4 sin(gamma), while a double Hermitian root would give zero. -/
theorem level_regular_of_tied_chambers (f : Flux)
    (hc : ∀ a b E : ℝ, (Hblock f a b).charpoly.eval (E:ℂ) =
      (((P f).eval E:ℝ):ℂ)-phase a-(phase a)⁻¹-phase ((f.q:ℝ)*b)-
        (phase ((f.q:ℝ)*b))⁻¹)
    (x E : ℝ) (hx : x ∈ band) (hE : (P f).eval E = 4*x) :
    (P f).derivative.eval E ≠ 0 := by
  classical
  let γ := Real.arccos x
  let M : ℝ → Block f := fun y => Hblock f y (y/f.q)
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hwrap (y : ℝ) : (f.q:ℝ)*(y/f.q) = y := by field_simp
  have hcos : Real.cos γ = x := Real.cos_arccos hx.1.le hx.2.le
  have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi
    (Real.arccos_pos.mpr hx.2) (Real.arccos_lt_pi.mpr hx.1)
  have hformula (y e : ℝ) : (M y).charpoly.eval (e:ℂ) =
      (((P f).eval e:ℝ):ℂ)-(4*Real.cos y:ℝ) := by
    rw [hc,hwrap]
    have hp := phase_pair y
    simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
    linear_combination -2*hp
  have hpoly : (M γ).charpoly = (P f).map Complex.ofRealHom - C ((4*Real.cos γ:ℝ):ℂ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro z ⟨e,rfl⟩
    change (M γ).charpoly.eval (e:ℂ) = _
    rw [hformula,eval_sub,eval_C]
    have hm := eval_map_apply (p := P f) Complex.ofRealHom e
    simpa only [Complex.ofRealHom_eq_coe] using congrArg
      (fun z : ℂ => z-((4*Real.cos γ:ℝ):ℂ)) hm.symm
  have hroot : (M γ).charpoly.eval (E:ℂ) = 0 := by
    rw [hformula,hcos,hE]
    simp
  intro hzero
  have hdouble : (M γ).charpoly.derivative.eval (E:ℂ) = 0 := by
    rw [hpoly]
    rw [derivative_sub,derivative_C,sub_zero,derivative_map]
    have hm := eval_map_apply (p := (P f).derivative) Complex.ofRealHom E
    simpa only [Complex.ofRealHom_eq_coe,hzero,Complex.ofReal_zero] using hm
  have hdiff : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) γ := by
    intro i j
    dsimp [M,Hblock,blockU,blockV,conjTranspose_apply,Matrix.diagonal,phase]
    split_ifs <;> fun_prop
  have hvanish := hermitian_double_root_phase_derivative M γ (E:ℂ)
    (Hblock_hermitian f γ (γ/f.q)) hdiff hroot hdouble
  have heq : (fun y => ((E:ℂ) • (1:Block f)-M y).det) =
      (fun y => (((P f).eval E:ℝ):ℂ)-(4*Real.cos y:ℝ)) := by
    funext y
    have hh := hformula y E
    rwa [eval_charpoly,scalar_apply,← smul_one_eq_diagonal] at hh
  rw [heq] at hvanish
  have hnonzero := (hasDerivAt_const γ (((P f).eval E:ℝ):ℂ)).sub
    (((Real.hasDerivAt_cos γ).const_mul 4).ofReal_comp)
  have hh := hvanish.unique hnonzero
  have hz : (4:ℝ)*Real.sin γ = 0 := by
    have hr := congrArg Complex.re hh
    simp only [Complex.sub_re,Complex.mul_re,Complex.neg_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.neg_im,Complex.zero_re,
      zero_mul,sub_zero] at hr
    linarith
  nlinarith

theorem simple_levelRoots_of_chambers (f : Flux) (hdeg : (P f).natDegree = f.q)
    (hc : ∀ a b E : ℝ, (Hblock f a b).charpoly.eval (E:ℂ) =
      (((P f).eval E:ℝ):ℂ)-phase a-(phase a)⁻¹-phase ((f.q:ℝ)*b)-
        (phase ((f.q:ℝ)*b))⁻¹)
    (x : ℝ) (hx : x ∈ band) :
    (levelRoots f x).card = f.q ∧ ∀ E ∈ levelRoots f x,
      (P f).eval E = 4*x ∧ (P f).derivative.eval E ≠ 0 := by
  classical
  have hs := level_splits_of_chambers f hc
  have hpdeg : 0 < (P f).natDegree := by rw [hdeg]; exact f.q_pos
  have hpd : (P f-C (4*x)).natDegree = f.q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa only [natDegree_C] using hpdeg), hdeg]
  have hp : P f-C (4*x) ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hpd
    exact (Nat.ne_of_gt f.q_pos) hpd.symm
  have hregular : ∀ E, (P f).eval E = 4*x → (P f).derivative.eval E ≠ 0 :=
    fun E hE => level_regular_of_tied_chambers f hc x E hx hE
  have hn : (P f-C (4*x)).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro E
    by_contra hh
    have hmult : 1 < (P f-C (4*x)).rootMultiplicity E := by
      rw [← Polynomial.count_roots]
      omega
    have hboth := (one_lt_rootMultiplicity_iff_isRoot hp).mp hmult
    have hval : (P f).eval E = 4*x := by simpa [IsRoot, sub_eq_zero] using hboth.1
    exact hregular E hval (by simpa [IsRoot] using hboth.2)
  constructor
  · unfold levelRoots
    rw [Multiset.toFinset_card_of_nodup hn, ← (hs x hx).natDegree_eq_card_roots, hpd]
  · intro E hE
    have he := (energy_mem_levelRoots_iff f hdeg x E).mp hE
    exact ⟨he,hregular E he⟩

end HarperSquare.BlockSteps

