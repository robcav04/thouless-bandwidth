import HarperSquare.EnergyLaurent
import HarperSquare.EnergyFull

noncomputable section
open scoped LaurentPolynomial ComplexConjugate
open Matrix Polynomial
namespace HarperSquare

def energyEastWrap : EnergyLaurent := LaurentPolynomial.C (LaurentPolynomial.T 1)
def energyWestWrap : EnergyLaurent := LaurentPolynomial.C (LaurentPolynomial.T (-1))
def energyNorthStep : EnergyLaurent := LaurentPolynomial.T 1
def energySouthStep : EnergyLaurent := LaurentPolynomial.T (-1)

@[simp] theorem energyPhaseEval_scalar (a b : ℝ) (z : ℂ) :
    energyPhaseEval a b (algebraMap ℂ EnergyLaurent z)=z := by
  simp [energyPhaseEval, LaurentPolynomial.algebraMap_apply]

@[simp] theorem energyPhaseEval_real (a b r : ℝ) :
    energyPhaseEval a b (algebraMap ℝ EnergyLaurent r)=(r:ℂ) := by
  simp [energyPhaseEval, LaurentPolynomial.algebraMap_apply]

@[simp] theorem energyPhaseEval_CC (a b : ℝ) (z : ℂ) :
    energyPhaseEval a b (LaurentPolynomial.C (LaurentPolynomial.C z))=z := by
  exact energyPhaseEval_scalar a b z

@[simp] theorem energyPhaseEval_east (a b : ℝ) :
    energyPhaseEval a b energyEastWrap=phase a := by
  simp [energyPhaseEval, energyEastWrap, energyPhaseUnit]
  rfl

@[simp] theorem energyPhaseEval_west (a b : ℝ) :
    energyPhaseEval a b energyWestWrap=(phase a)⁻¹ := by
  simp [energyPhaseEval, energyWestWrap, energyPhaseUnit]
  rfl

@[simp] theorem energyPhaseEval_north (a b : ℝ) :
    energyPhaseEval a b energyNorthStep=phase b := by
  simp [energyPhaseEval, energyNorthStep, energyPhaseUnit]
  rfl

@[simp] theorem energyPhaseEval_south (a b : ℝ) :
    energyPhaseEval a b energySouthStep=(phase b)⁻¹ := by
  simp [energyPhaseEval, energySouthStep, energyPhaseUnit]
  rfl

def energyFormalU (f : Flux) (z : EnergyLaurent) :
    Matrix (Fin f.q) (Fin f.q) EnergyLaurent := fun j m =>
  if m.val=(j.val+1)%f.q then if j.val+1=f.q then z else 1 else 0

def energyFormalHarper (f : Flux) : Matrix (Fin f.q) (Fin f.q) EnergyLaurent :=
  energyFormalU f energyEastWrap +
    Matrix.diagonal (fun j => algebraMap ℂ EnergyLaurent (omega f^j.val)*energyNorthStep) +
      (energyFormalU f energyWestWrap).transpose +
        Matrix.diagonal (fun j => algebraMap ℂ EnergyLaurent (conj (omega f^j.val))*energySouthStep)

/-- Evaluation of the two independent formal twists gives the actual Bloch matrix. -/
theorem energyFormalHarper_phase (f : Flux) (a b : ℝ) :
    (energyFormalHarper f).map (energyPhaseEval a b)=Hblock f a b := by
  have hU : (energyFormalU f energyEastWrap).map (energyPhaseEval a b)=blockU f a := by
    ext i j
    simp only [Matrix.map_apply,energyFormalU,blockU]
    split_ifs <;> simp
  have hW : ((energyFormalU f energyWestWrap).transpose).map (energyPhaseEval a b)=
      (blockU f a).conjTranspose := by
    ext i j
    simp only [Matrix.map_apply,transpose_apply,conjTranspose_apply,energyFormalU,blockU]
    split_ifs <;> simp [Complex.star_def,phase_conj]
  have hV : (Matrix.diagonal (fun j : Fin f.q =>
      algebraMap ℂ EnergyLaurent (omega f^j.val)*energyNorthStep)).map
        (energyPhaseEval a b)=blockV f b := by
    rw [blockV_clock]
    ext i j
    by_cases hij : i=j
    · subst j
      simp [Matrix.map_apply,northClock,Matrix.smul_apply,smul_eq_mul,mul_comm]
    · simp [Matrix.map_apply,northClock,diagonal_apply,hij]
  have hS : (Matrix.diagonal (fun j : Fin f.q =>
      algebraMap ℂ EnergyLaurent (conj (omega f^j.val))*energySouthStep)).map
        (energyPhaseEval a b)=(blockV f b).conjTranspose := by
    rw [blockV_clock]
    ext i j
    by_cases hij : i=j
    · subst j
      simp [Matrix.map_apply,northClock,Matrix.smul_apply,smul_eq_mul,
        conjTranspose_apply,phase_conj,mul_comm]
    · simp [Matrix.map_apply,northClock,diagonal_apply,conjTranspose_apply,hij,Ne.symm hij]
  simp only [energyFormalHarper,Matrix.map_add _ (energyPhaseEval a b).map_add,
    hU,hW,hV,hS,Hblock]

def energyFormalWrap (f : Flux) : EnergyLaurent :=
  energyEastWrap+energyWestWrap+energyNorthStep^f.q+energySouthStep^f.q

theorem energyFormal_chambers (f : Flux) :
    (energyFormalHarper f).charpoly=(P f).map (algebraMap ℝ EnergyLaurent)-
      Polynomial.C (energyFormalWrap f) := by
  apply Polynomial.ext
  intro k
  apply energyLaurent_ext
  intro a b
  have hchar : ((energyFormalHarper f).charpoly).map (energyPhaseEval a b)=
      (Hblock f a b).charpoly := by
    rw [← Matrix.charpoly_map, energyFormalHarper_phase]
  have hc : (energyPhaseEval a b).comp (algebraMap ℝ EnergyLaurent)=Complex.ofRealHom := by
    ext r
    exact energyPhaseEval_real a b r
  have hw : energyPhaseEval a b (energyFormalWrap f)=
      phase a+(phase a)⁻¹+phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹ := by
    simp only [energyFormalWrap,map_add,map_pow,energyPhaseEval_east,energyPhaseEval_west,
      energyPhaseEval_north,energyPhaseEval_south,← energy_phase_nat_mul,inv_pow]
  rw [energy_chambers_polynomial] at hchar
  have hmap : ((energyFormalHarper f).charpoly).map (energyPhaseEval a b)=
      ((P f).map (algebraMap ℝ EnergyLaurent)-Polynomial.C (energyFormalWrap f)).map
        (energyPhaseEval a b) := by
    rw [hchar, Polynomial.map_sub,Polynomial.map_map,hc,Polynomial.map_C,hw]
  have hh := congrArg (fun p : ℂ[X] => p.coeff k) hmap
  simpa only [Polynomial.coeff_map] using hh

/-- Cayley–Hamilton over the formal wrap ring is the operator Chambers polynomial identity. -/
theorem energyFormal_cayley_hamilton (f : Flux) :
    Polynomial.aeval (energyFormalHarper f) (P f)=
      Matrix.scalar (Fin f.q) (energyFormalWrap f) := by
  have h := Matrix.aeval_self_charpoly (energyFormalHarper f)
  rw [energyFormal_chambers,map_sub,Polynomial.aeval_C] at h
  have he : Polynomial.aeval (energyFormalHarper f) (P f)=
      Polynomial.aeval (energyFormalHarper f) ((P f).map (algebraMap ℝ EnergyLaurent)) := by
    apply Polynomial.aeval_eq_aeval_map
    rfl
  rw [← he] at h
  exact sub_eq_zero.mp h

end HarperSquare
