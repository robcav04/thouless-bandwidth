import HarperSquare.Core
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open scoped Topology
open Matrix Polynomial Filter
namespace HarperSquare.StopProofs

lemma row_z_analytic (f : Flux) (u Y z : ℂ) (j : ℕ) (hz : z≠0) (i l : Fin 2) :
    AnalyticAt ℂ (fun z => Frow f u z Y j i l) z := by
  fin_cases i <;> fin_cases l <;> dsimp [Frow, rowOver]
  · exact analyticAt_const.div analyticAt_id hz
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const.mul analyticAt_id

lemma ordered_entry_analytic (A : ℕ → ℂ → Mat₂ ℂ) (z : ℂ)
    (ha : ∀ j i l, AnalyticAt ℂ (fun z => A j z i l) z) :
    ∀ n i l, AnalyticAt ℂ (fun z => ordered (fun j => A j z) n i l) z := by
  intro n
  induction n with
  | zero => intro i l; exact analyticAt_const
  | succ n ih =>
    intro i l
    simp only [ordered, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((ha n i 0).mul (ih 0 l)).add ((ha n i 1).mul (ih 1 l))

lemma D_z_analytic (f : Flux) (u z : ℂ) (hz : z≠0) : AnalyticAt ℂ (D f u) z := by
  unfold D transfer Matrix.trace Matrix.diag
  simp only [Fin.sum_univ_two]
  have h := ordered_entry_analytic (fun j z => Frow f u z (-1) j) z
    (fun j i l => row_z_analytic f u (-1) z j hz i l)
  exact (h f.q 0 0).add (h f.q 1 1)

lemma D_joint_differentiable (f : Flux) (u z : ℂ) (hu : u≠0) (hz : z≠0) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => D f p.1 p.2) (u,z) := by
  have hr : ∀ j i l, DifferentiableAt ℂ
      (fun p : ℂ × ℂ => Frow f p.1 p.2 (-1) j i l) (u,z) := by
    have hf : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1) (u,z) := differentiableAt_fst
    have hg : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.2) (u,z) := differentiableAt_snd
    intro j i l
    fin_cases i <;> fin_cases l <;> dsimp [Frow, rowOver]
    · convert! (hf.add (hf.inv hu)).mul (hg.inv hz) using 1 <;> funext p <;> simp [div_eq_mul_inv]
    · convert! hf.sub ((differentiableAt_const (omega f^j*(-1))).mul (hf.inv hu)) using 1 <;>
        funext p <;> simp [div_eq_mul_inv]
    · convert! hf.sub ((differentiableAt_const ((omega f^j*(-1))⁻¹)).mul (hf.inv hu)) using 1 <;>
        funext p <;> simp [div_eq_mul_inv]
    · exact (hf.add (hf.inv hu)).mul hg
  have ho : ∀ n i l, DifferentiableAt ℂ
      (fun p : ℂ × ℂ => ordered (Frow f p.1 p.2 (-1)) n i l) (u,z) := by
    intro n
    induction n with
    | zero => intro i l; exact differentiableAt_const ((1 : Mat₂ ℂ) i l)
    | succ n ih =>
      intro i l
      simp only [ordered, Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hr n i 0).mul (ih 0 l)).add ((hr n i 1).mul (ih 1 l))
  unfold D transfer Matrix.trace Matrix.diag
  simp only [Fin.sum_univ_two]
  exact (ho f.q 0 0).add (ho f.q 1 1)

lemma bivariate_chain_rule (F : ℂ × ℂ → ℂ) (a b : ℝ → ℂ) (a' b' : ℂ) (k : ℝ)
    (hf : DifferentiableAt ℂ F (a k,b k))
    (ha : HasDerivAt a a' k) (hb : HasDerivAt b b' k) :
    HasDerivAt (fun s => F (a s,b s))
      (a'*deriv (fun u => F (u,b k)) (a k)+b'*deriv (fun z => F (a k,z)) (b k)) k := by
  let L := fderiv ℂ F (a k,b k)
  have h := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt k (ha.prodMk hb)
  have h1 := hf.hasFDerivAt.comp_hasDerivAt (a k)
    ((hasDerivAt_id (a k)).prodMk (hasDerivAt_const (a k) (b k)))
  have h2 := hf.hasFDerivAt.comp_hasDerivAt (b k)
    ((hasDerivAt_const (b k) (a k)).prodMk (hasDerivAt_id (b k)))
  simp only [Function.comp_def, id_eq] at h1 h2
  rw [h1.deriv, h2.deriv]
  convert h using 1
  · rfl
  · have he : (a',b')=a' • ((1:ℂ),0)+b' • ((0:ℂ),1) := by ext <;> simp
    change a'*L (1,0)+b'*L (0,1)=L (a',b')
    rw [he, map_add, map_smul, map_smul]
    rfl

lemma rapidity_derivative (k : ℝ) (hk : Real.sin k≠0) :
    HasDerivAt rapidity (-rapidity k/Real.sin k) k := by
  have hs : Real.sin (k/2)≠0 := by
    intro h
    apply hk
    rw [show k=k/2+k/2 by ring, Real.sin_add, h]
    ring
  have hc : Real.cos (k/2)≠0 := by
    intro h
    apply hk
    rw [show k=k/2+k/2 by ring, Real.sin_add, h]
    ring
  have hd := ((Real.hasDerivAt_cos (k/2)).comp k ((hasDerivAt_id k).div_const 2)).div
    ((Real.hasDerivAt_sin (k/2)).comp k ((hasDerivAt_id k).div_const 2)) (by simpa using hs)
  convert hd using 1
  · rfl
  · dsimp [rapidity]
    have hsin : Real.sin k=2*Real.sin (k/2)*Real.cos (k/2) := by
      have h := Real.sin_two_mul (k/2)
      convert h using 1 <;> congr 1 <;> ring
    rw [hsin]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (k/2)]

lemma rho_derivative (k : ℝ) (hk : Real.sin k≠0) (hu : rapidity k≠0) :
    HasDerivAt (fun s => Real.log |rapidity s|) (-1/Real.sin k) k := by
  have h := (rapidity_derivative k hk).log hu
  convert h using 1
  · simp [Real.log_abs]
  · field_simp

lemma phase_derivative (θ : ℝ → ℝ) (t : ℝ) (hd : DifferentiableAt ℝ θ t) :
    HasDerivAt (fun s => phase (θ s))
      (Complex.I*phase (θ t)*((deriv θ t:ℝ):ℂ)) t := by
  convert (hd.hasDerivAt.ofReal_comp.mul_const Complex.I).cexp using 1
  · rfl
  · dsimp [phase]
    ring

lemma Dtheta_real (f : Flux) (u : ℂ) (θ : ℝ)
    (hr : ∀ a : ℝ, (D f u (phase a)).im=0) :
    (Dtheta f u (phase θ)).im=0 := by
  have hd := ((D_z_analytic f u (phase θ) (Complex.exp_ne_zero _)).differentiableAt.hasDerivAt).comp θ
    (phase_derivative id θ differentiableAt_id)
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hd
  have hconst : (fun a : ℝ => (D f u (phase a)).im) =ᶠ[𝓝 θ] (fun _ => (0:ℝ)) :=
    Eventually.of_forall hr
  have he := (him.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const θ (0:ℝ))
  simpa [Dtheta, mul_comm, mul_left_comm, mul_assoc] using he

lemma inverse_phase_derivative (f : Flux) (u : ℂ) (θ : ℝ → ℝ) (t : ℝ)
    (hd : DifferentiableAt ℝ θ t)
    (hl : (fun s => D f u (phase (θ s))) =ᶠ[𝓝 t] (fun s => (s:ℂ))) :
    deriv θ t = (1/Dtheta f u (phase (θ t))).re := by
  have hz : phase (θ t)≠0 := Complex.exp_ne_zero _
  have h := ((D_z_analytic f u _ hz).differentiableAt.hasDerivAt).comp t
    (phase_derivative θ t hd)
  have he := (h.congr_of_eventuallyEq hl.symm).unique (hasDerivAt_id t).ofReal_comp
  have he' : Dtheta f u (phase (θ t))*((deriv θ t:ℝ):ℂ)=1 := by
    dsimp [Dtheta]
    simpa [mul_comm, mul_left_comm, mul_assoc] using he
  have hn : Dtheta f u (phase (θ t))≠0 := by intro hz; simp [hz] at he'
  have hi : ((deriv θ t:ℝ):ℂ)=1/Dtheta f u (phase (θ t)) := by
    apply (eq_div_iff hn).mpr
    simpa [mul_comm] using he'
  simpa using congrArg Complex.re hi

end HarperSquare.StopProofs
