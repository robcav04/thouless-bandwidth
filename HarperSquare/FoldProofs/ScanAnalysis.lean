import HarperSquare.Clock
import HarperSquare.FoldProofs.LogHarmonics
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open scoped Topology
open MeasureTheory Filter Set Polynomial Matrix
namespace HarperSquare.FoldProofs

theorem ordered_entry_analytic (A : ℕ → ℂ → Mat₂ ℂ) (z : ℂ)
    (hA : ∀ n i j, AnalyticAt ℂ (fun w => A n w i j) z)
    (n : ℕ) (i j : Fin 2) :
    AnalyticAt ℂ (fun w => ordered (fun m => A m w) n i j) z := by
  induction n generalizing i j with
  | zero => simpa only [ordered] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : Mat₂ ℂ) i j) z)
  | succ n ih =>
    simp only [ordered, Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (hA n i k).mul (ih k j)

theorem trace_analytic (f : Flux) (u z : ℂ) (hz : z ≠ 0) : AnalyticAt ℂ (D f u) z := by
  have hrow : ∀ n i j, AnalyticAt ℂ (fun w => Frow f u w (-1) n i j) z := by
    intro n i j
    fin_cases i <;> fin_cases j <;> simp [Frow, rowOver] <;> fun_prop (disch := assumption)
  have hh := ordered_entry_analytic (fun n w => Frow f u w (-1) n) z hrow f.q
  have he : D f u = (fun w => ordered (fun n => Frow f u w (-1) n) f.q 0 0 +
      ordered (fun n => Frow f u w (-1) n) f.q 1 1) := by
    funext w
    simp [D, transfer, Matrix.trace, Fin.sum_univ_two]
  rw [he]
  simpa only [Pi.add_def] using (hh 0 0).add (hh 1 1)

theorem trace_theta_real (f : Flux) (u : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    (Dtheta f u z).im = 0 := by
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff z).mp hz
  change phase θ = z at hθ
  subst z
  have hD := (trace_analytic f (u:ℂ) (phase θ) (Complex.exp_ne_zero _)).differentiableAt.hasDerivAt
  have hE : HasDerivAt (fun w : ℂ => Complex.exp (w*Complex.I))
      (Complex.exp ((θ:ℂ)*Complex.I)*Complex.I) (θ:ℂ) := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp ((θ:ℂ)*Complex.I)).comp
      (θ:ℂ) ((hasDerivAt_id (θ:ℂ)).mul_const Complex.I)
  have hh := ((hD.comp (θ:ℂ) hE).const_mul (-Complex.I)).real_of_complex
  have he : (fun t : ℝ => (-Complex.I*D f u (Complex.exp ((t:ℂ)*Complex.I))).re) =
      (fun _ : ℝ => (0:ℝ)) := by
    funext t
    simpa only [phase, Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
      Complex.neg_im, Complex.I_im, neg_mul, one_mul, zero_sub, neg_neg] using
      prop6a_trace_real f u (phase t) (phase_norm t)
  change HasDerivAt (fun t : ℝ => (-Complex.I*D f u (Complex.exp ((t:ℂ)*Complex.I))).re) _ θ at hh
  rw [he] at hh
  have hv := hh.unique (hasDerivAt_const θ (0:ℝ))
  simpa only [Dtheta, phase, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero, zero_mul, mul_zero,
    neg_mul, mul_neg, one_mul, mul_one, zero_sub, sub_zero, zero_add, add_zero, neg_neg,
    mul_comm, mul_left_comm, mul_assoc] using hv

theorem inverse_theta_norm (f : Flux) (u : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(Dtheta f u z)⁻¹‖ = |((Dtheta f u z)⁻¹).re| := by
  have hreal : Dtheta f u z = ((Dtheta f u z).re:ℂ) := by
    apply Complex.ext <;> simp [trace_theta_real f u z hz]
  rw [hreal]
  simp

theorem band_trace_roots (f : Flux) (k s : ℝ) (hk : Real.sin k ≠ 0) (hs : s ∈ band) :
    {z : ℂ | ‖z‖ = 1 ∧ D f (rapidity k) z = 4*s} = (tickRoots f k (4*s) : Set ℂ) := by
  ext z
  constructor
  · intro hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    have hc := prop6a_chambers f (Real.arccos s) (Real.arccos s/f.q) k hk z hz0
    have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt f.q_pos
    have hwrap : (f.q:ℝ)*(Real.arccos s/f.q) = Real.arccos s := by field_simp
    rw [hwrap] at hc
    have hp : phase (Real.arccos s)+(phase (Real.arccos s))⁻¹ = 2*(s:ℂ) := by
      rw [phase_pair, Real.cos_arccos hs.1.le hs.2.le]
    have hzero : D f (rapidity k) z-phase (Real.arccos s)-(phase (Real.arccos s))⁻¹-
        phase (Real.arccos s)-(phase (Real.arccos s))⁻¹ = 0 := by
      rw [hz.2]
      linear_combination -2*hp
    rw [hzero, mul_zero] at hc
    simp only [tickRoots, Multiset.mem_toFinset, Finset.mem_coe,
      Polynomial.mem_roots (tiedTick f k (4*s)).charpoly_monic.ne_zero, Polynomial.IsRoot]
    simpa only [tiedTick, show 4*s/4 = s by ring] using hc
  · intro hz
    have hh := (prop6a_simple f k (4*s) hk (by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
      nlinarith [abs_lt.mpr hs])).2 z hz
    exact ⟨hh.1, by exact_mod_cast hh.2.1⟩

end HarperSquare.FoldProofs
