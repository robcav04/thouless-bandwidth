import HarperSquare.ProveSite.CutGauge
import HarperSquare.ProveSite.UnitaryLink

/-! The literal block form (5.3) and its site rephasing, as used in
both steps of Proposition 5.3. -/
noncomputable section
open Matrix
namespace HarperSquare.ProveSite

def cutAlpha (k : ℝ) : ℂ := (Real.cos (k/2):ℂ)*(Real.sin (k/2):ℂ)
def cutPlus (f : Flux) (k : ℝ) (j : Fin f.q) : ℂ :=
  (Real.cos (k/2):ℂ)^2+(Real.sin (k/2):ℂ)^2*omega f^j.val
def cutMinus (f : Flux) (k : ℝ) (j : Fin f.q) : ℂ :=
  (Real.cos (k/2):ℂ)^2+(Real.sin (k/2):ℂ)^2*omega f^(-((j.val:ℤ)+1))
def cutShift (f : Flux) : Block f := lowerPath f.q (fun j => (chord f j:ℂ))
def positiveCutTick (f : Flux) (k : ℝ) : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ :=
  channels (cutAlpha k • cutShift f) (-Complex.I • diagonal (cutPlus f k))
    (-Complex.I • diagonal (cutMinus f k)) (cutAlpha k • (cutShift f).conjTranspose)
def siteGauge {q : ℕ} (d : Fin q → ℂ) : Matrix (Bool × Fin q) (Bool × Fin q) ℂ :=
  diagonal (fun j => d j.2)

theorem diagonal_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (hd : ∀ j, ‖d j‖=1) :
    (diagonal d).conjTranspose*diagonal d=1 := by
  have he (j : ι) : star (d j)*d j=1 := by
    rw [Complex.star_def,Complex.conj_mul',hd]
    norm_num
  ext i j
  by_cases hij : i=j
  · subst j
    simpa using he i
  · simp [diagonal_conjTranspose,diagonal_mul,hij]

theorem diagonal_gauge_diagonal {q : ℕ} (d v : Fin q → ℂ)
    (hd : ∀ j, ‖d j‖=1) :
    (diagonal d).conjTranspose*diagonal v*diagonal d=diagonal v := by
  have he (j : Fin q) : star (d j)*d j=1 := by
    rw [Complex.star_def,Complex.conj_mul',hd]
    norm_num
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [diagonal_conjTranspose,diagonal_mul,mul_diagonal,diagonal_apply_eq,Pi.star_apply]
    calc
      star (d i)*v i*d i=(star (d i)*d i)*v i := by ring
      _=v i := by rw [he,one_mul]
  · simp [diagonal_conjTranspose,diagonal_mul,mul_diagonal,hij]

theorem channels_gauge {q : ℕ} (d : Fin q → ℂ)
    (A B C D : Matrix (Fin q) (Fin q) ℂ) :
    (siteGauge d).conjTranspose*channels A B C D*siteGauge d =
      channels ((diagonal d).conjTranspose*A*diagonal d)
        ((diagonal d).conjTranspose*B*diagonal d)
        ((diagonal d).conjTranspose*C*diagonal d)
        ((diagonal d).conjTranspose*D*diagonal d) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases i <;> cases j <;>
    simp [siteGauge,channels,diagonal_conjTranspose,diagonal_mul,mul_diagonal]

theorem reflecting_blocks (f : Flux) (k : ℝ) :
    reflectingTick f k = channels (cutAlpha k • (cutEast f+cutNorth f))
      (-Complex.I • diagonal (cutPlus f k)) (-Complex.I • diagonal (cutMinus f k))
      (cutAlpha k • (cutEast f+cutNorth f).conjTranspose) := by
  rw [reflectingTick,pulse_pair_blocks,cut_forward_diagonal,cut_backward_diagonal]
  congr 1 <;> congr 1 <;> ext i j <;> by_cases hij : i=j <;>
    simp [cutPlus,cutMinus,Matrix.smul_apply,Matrix.one_apply,diagonal_apply,hij]
theorem positive_cut_gauge (f : Flux) :
    ∃ d : Fin f.q → ℂ, (∀ j, ‖d j‖=1) ∧
      ∀ k, (siteGauge d).conjTranspose*reflectingTick f k*siteGauge d=positiveCutTick f k := by
  obtain ⟨d,hd,hS⟩ := cut_lower_rephasing f
  have hD := diagonal_unitary d hd
  have hSa : (diagonal d).conjTranspose*(cutEast f+cutNorth f).conjTranspose*diagonal d =
      (cutShift f).conjTranspose := by
    have hh := congrArg Matrix.conjTranspose hS
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc,cutShift] using hh
  refine ⟨d,hd,?_⟩
  intro k
  rw [reflecting_blocks,channels_gauge]
  simp only [positiveCutTick,Matrix.mul_smul,Matrix.smul_mul,hS,hSa,
    diagonal_gauge_diagonal d _ hd,cutShift]

theorem siteGauge_norm {f : Flux} (d : Fin f.q → ℂ) (hd : ∀ j, ‖d j‖=1)
    (ψ : EndVector f) (b : Bool) (j : Fin f.q) :
    ‖((siteGauge d).conjTranspose.mulVec ψ) (b,j)‖=‖ψ (b,j)‖ := by
  simp [siteGauge,diagonal_conjTranspose,mulVec_diagonal,norm_mul,hd]

end HarperSquare.ProveSite

