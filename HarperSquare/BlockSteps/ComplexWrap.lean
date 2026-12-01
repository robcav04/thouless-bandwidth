import HarperSquare.EnergyFormal
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Appendix A.2, Step 1: transfer eigenvalues are complex east wraps.
Evaluate the direct formal Chambers identity at such a nonzero wrap;
no interpolation of the fibre characteristic polynomial is involved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped LaurentPolynomial ComplexConjugate
open Matrix Polynomial
namespace HarperSquare.BlockSteps

def complexWrapEval (μ : ℂˣ) (b : ℝ) : EnergyLaurent →+* ℂ :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) μ) (energyPhaseUnit b)

@[simp] theorem complexWrapEval_scalar (μ : ℂˣ) (b : ℝ) (z : ℂ) :
    complexWrapEval μ b (algebraMap ℂ EnergyLaurent z) = z := by
  simp [complexWrapEval,LaurentPolynomial.algebraMap_apply]

@[simp] theorem complexWrapEval_real (μ : ℂˣ) (b r : ℝ) :
    complexWrapEval μ b (algebraMap ℝ EnergyLaurent r) = (r:ℂ) := by
  simp [complexWrapEval,LaurentPolynomial.algebraMap_apply]

@[simp] theorem complexWrapEval_double_C (μ : ℂˣ) (b : ℝ) (z : ℂ) :
    complexWrapEval μ b (LaurentPolynomial.C (LaurentPolynomial.C z)) = z := by
  simp [complexWrapEval]

@[simp] theorem complexWrapEval_east (μ : ℂˣ) (b : ℝ) :
    complexWrapEval μ b energyEastWrap = μ := by simp [complexWrapEval,energyEastWrap]
@[simp] theorem complexWrapEval_west (μ : ℂˣ) (b : ℝ) :
    complexWrapEval μ b energyWestWrap = (μ:ℂ)⁻¹ := by simp [complexWrapEval,energyWestWrap]
@[simp] theorem complexWrapEval_north (μ : ℂˣ) (b : ℝ) :
    complexWrapEval μ b energyNorthStep = phase b := by
  simp [complexWrapEval,energyNorthStep,energyPhaseUnit]
@[simp] theorem complexWrapEval_south (μ : ℂˣ) (b : ℝ) :
    complexWrapEval μ b energySouthStep = (phase b)⁻¹ := by
  simp [complexWrapEval,energySouthStep,energyPhaseUnit]

def complexForward (f : Flux) (μ : ℂ) : Block f := fun j m =>
  if m.val = (j.val+1)%f.q then if j.val+1 = f.q then μ else 1 else 0

def complexBlock (f : Flux) (μ : ℂ) (b : ℝ) : Block f :=
  complexForward f μ + (complexForward f μ⁻¹).transpose + blockV f b + (blockV f b).conjTranspose

theorem complexWrap_matrix (f : Flux) (μ : ℂˣ) (b : ℝ) :
    (energyFormalHarper f).map (complexWrapEval μ b) = complexBlock f μ b := by
  have hU : (energyFormalU f energyEastWrap).map (complexWrapEval μ b) = complexForward f μ := by
    ext i j
    simp only [Matrix.map_apply,energyFormalU,complexForward]
    split_ifs <;> simp
  have hW : ((energyFormalU f energyWestWrap).transpose).map (complexWrapEval μ b) =
      (complexForward f (μ:ℂ)⁻¹).transpose := by
    ext i j
    simp only [Matrix.map_apply,transpose_apply,energyFormalU,complexForward]
    split_ifs <;> simp
  have hV : (diagonal (fun j : Fin f.q =>
      algebraMap ℂ EnergyLaurent (omega f^j.val)*energyNorthStep)).map (complexWrapEval μ b) =
      blockV f b := by
    rw [blockV_clock]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.map_apply,northClock,Matrix.smul_apply,smul_eq_mul,mul_comm]
    · simp [Matrix.map_apply,northClock,diagonal_apply,hij]
  have hS : (diagonal (fun j : Fin f.q =>
      algebraMap ℂ EnergyLaurent (conj (omega f^j.val))*energySouthStep)).map (complexWrapEval μ b) =
      (blockV f b).conjTranspose := by
    rw [blockV_clock]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.map_apply,northClock,Matrix.smul_apply,smul_eq_mul,
        conjTranspose_apply,phase_conj,mul_comm]
    · simp [Matrix.map_apply,northClock,diagonal_apply,hij,Ne.symm hij,conjTranspose_apply]
  simp only [energyFormalHarper,Matrix.map_add _ (complexWrapEval μ b).map_add,
    hU,hV,hW,hS,complexBlock]
  abel

theorem complexForward_right (f : Flux) (hq : 2 ≤ f.q) (μ : ℂ) (j m : Fin f.q) :
    complexForward f μ j m = AubryAndre.Fibre.rightHop f.q hq μ (Pi.single m 1) j := by
  by_cases hj : j.val+1 < f.q
  · simp [complexForward,AubryAndre.Fibre.rightHop,hj,Nat.mod_eq_of_lt hj,
      ne_of_lt hj,Pi.single_apply,Fin.ext_iff,eq_comm]
  · have he : j.val+1 = f.q := by omega
    simp [complexForward,AubryAndre.Fibre.rightHop,hj,he,AubryAndre.Fibre.firstSite,
      Pi.single_apply,Fin.ext_iff,eq_comm]

theorem complexForward_left (f : Flux) (hq : 2 ≤ f.q) (μ : ℂ) (j m : Fin f.q) :
    (complexForward f μ⁻¹).transpose j m =
      AubryAndre.Fibre.leftHop f.q hq μ (Pi.single m 1) j := by
  simp only [transpose_apply]
  by_cases hm : m.val+1 = f.q
  · have hmod : (m.val+1)%f.q = 0 := by simp [hm]
    by_cases hj : 0 < j.val
    · have hj0 : j.val ≠ 0 := by omega
      have hne : j.val-1 ≠ m.val := by omega
      simp [complexForward,hmod,hj0,AubryAndre.Fibre.leftHop,hj,Pi.single_apply,
        Fin.ext_iff,hne,Ne.symm hne]
    · have hj0 : j.val = 0 := by omega
      have hmval : m.val = f.q-1 := by omega
      simp [complexForward,hmod,hj0,hm,AubryAndre.Fibre.leftHop,hj,Pi.single_apply,
        AubryAndre.Fibre.lastSite,Fin.ext_iff,hmval,Nat.sub_add_cancel f.q_pos]
  · have hmlt : m.val+1 < f.q := by omega
    rw [show complexForward f μ⁻¹ m j = if j.val = m.val+1 then 1 else 0 by
      simp [complexForward,Nat.mod_eq_of_lt hmlt,hm]]
    by_cases hj : 0 < j.val
    · have he : j.val = m.val+1 ↔ j.val-1 = m.val := by omega
      simp [AubryAndre.Fibre.leftHop,hj,Pi.single_apply,Fin.ext_iff,he,eq_comm]
    · have hj0 : j.val = 0 := by omega
      have hmval : m.val ≠ f.q-1 := by omega
      simp [hj0,AubryAndre.Fibre.leftHop,hj,Pi.single_apply,
        AubryAndre.Fibre.lastSite,Fin.ext_iff,hmval,Ne.symm hmval]

theorem complexBlock_fibre (f : Flux) (hq : 2 ≤ f.q) (μ : ℂ) (b : ℝ) :
    complexBlock f μ b = AubryAndre.Fibre.fibreMatrix
      (fun n => (AubryAndre.potential (frequency f) 1 (b/(2*Real.pi)) n:ℂ)) f.q hq μ := by
  have he : complexBlock f μ b = complexForward f μ +
      (complexForward f μ⁻¹).transpose + (blockV f b + (blockV f b).conjTranspose) := by
    dsimp only [complexBlock]
    abel
  rw [he,blockV_real_diagonal]
  ext i j
  simp only [Matrix.add_apply,complexForward_right f hq,complexForward_left f hq,
    AubryAndre.Fibre.fibreMatrix,LinearMap.toMatrix'_apply,LinearMap.coe_mk,AddHom.coe_mk,
    AubryAndre.Fibre.fibreMap]
  congr 1
  simp [diagonal_apply,Pi.single_apply,mul_ite,eq_comm]

theorem complex_wrap_charpoly (f : Flux) (hq : 2 ≤ f.q) (μ : ℂˣ) (b : ℝ) :
    (AubryAndre.Fibre.fibreMatrix
      (fun n => (AubryAndre.potential (frequency f) 1 (b/(2*Real.pi)) n:ℂ)) f.q hq μ).charpoly =
      (P f).map Complex.ofRealHom - C ((μ:ℂ)+(μ:ℂ)⁻¹+
        phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹) := by
  have hh := congrArg (Polynomial.map (complexWrapEval μ b)) (energyFormal_chambers f)
  have hc : (complexWrapEval μ b).comp (algebraMap ℝ EnergyLaurent) = Complex.ofRealHom := by
    ext r
    exact complexWrapEval_real μ b r
  have hw : complexWrapEval μ b (energyFormalWrap f) =
      (μ:ℂ)+(μ:ℂ)⁻¹+phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹ := by
    simp only [energyFormalWrap,map_add,map_pow,complexWrapEval_east,complexWrapEval_west,
      complexWrapEval_north,complexWrapEval_south,← energy_phase_nat_mul,inv_pow]
  rw [← Matrix.charpoly_map,complexWrap_matrix,complexBlock_fibre f hq,
    Polynomial.map_sub,Polynomial.map_map,hc,Polynomial.map_C,hw] at hh
  exact hh

/-- A.2 Step 1: choose an actual transfer multiplier, pass to its Bloch
solution and finite fibre, and apply Chambers at this complex east wrap. -/
theorem discriminant_from_chambers (f : Flux) (hq : 2 ≤ f.q) (E φ : ℝ) :
    AubryAndre.Periodic.discriminant (E:ℂ)
      (fun n => (AubryAndre.potential (frequency f) 1 (φ/(2*Real.pi)) n:ℂ)) f.q =
        (((P f).eval E-2*Real.cos (f.q*φ):ℝ):ℂ) := by
  let W : ℤ → ℂ := fun n => (AubryAndre.potential (frequency f) 1 (φ/(2*Real.pi)) n:ℂ)
  have hW : ∀ n : ℤ, W (n+f.q) = W n := fun n =>
    congrArg Complex.ofReal (harper_potential_periodic f φ n)
  obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue (AubryAndre.Periodic.monodromy (E:ℂ) W f.q).toLin'
  obtain ⟨v,hv⟩ := hμ.exists_hasEigenvector
  have hm : AubryAndre.Periodic.IsMultiplier (E:ℂ) W f.q μ :=
    ⟨v,hv.2,Module.End.mem_eigenspace_iff.mp hv.1⟩
  have hμ0 := hm.ne_zero
  have hb := (AubryAndre.Periodic.isMultiplier_iff_exists_bloch (E:ℂ) W f.q μ hW).mp hm
  have hf := (AubryAndre.Fibre.fibre_eigenvalue_iff_bloch (E:ℂ) W f.q hq μ hμ0 hW).mpr hb
  have hroot := (charpoly_root_iff_eigenvector (AubryAndre.Fibre.fibreMatrix W f.q hq μ) (E:ℂ)).mpr hf
  have hc := congrArg (fun p : ℂ[X] => p.eval (E:ℂ))
    (complex_wrap_charpoly f hq (Units.mk0 μ hμ0) φ)
  simp only [Units.val_mk0] at hc
  dsimp only [W] at hroot
  rw [hroot] at hc
  have hp : ((P f).map Complex.ofRealHom).eval (E:ℂ) = (((P f).eval E:ℝ):ℂ) := by
    simpa only [Complex.ofRealHom_eq_coe] using eval_map_apply (p := P f) Complex.ofRealHom E
  simp only [eval_sub,eval_C,Units.val_mk0,hp] at hc
  have ht := (AubryAndre.Periodic.isMultiplier_iff_trace (E:ℂ) W f.q μ hμ0).mp hm
  have hphase := phase_pair ((f.q:ℝ)*φ)
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination ht+hc-hphase

end HarperSquare.BlockSteps
