import HarperSquare.RowProofs.PhysicalFrame
import HarperSquare.RowProofs.Analytic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Matrix Filter
open scoped Topology
namespace HarperSquare.RowProofs

theorem phase_hasDerivAt (a : ℝ) : HasDerivAt phase (phase a*Complex.I) a := by
  have h : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 a := Complex.ofRealCLM.hasDerivAt
  simpa [phase] using! (h.mul_const Complex.I).cexp

theorem phase_eventually_ne (a : ℝ) (c : ℂ) :
    ∀ᶠ x in 𝓝[≠] a, phase x ≠ c := by
  by_cases h : phase a=c
  · rw [← h]
    exact (phase_hasDerivAt a).eventually_ne
      (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)
  · exact ((phase_hasDerivAt a).continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds

theorem blockU_continuous (f : Flux) : Continuous (blockU f) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [blockU]
  split_ifs <;> (try unfold phase) <;> fun_prop

theorem swap_continuous (f : Flux) (A : ℝ → Block f) (hA : Continuous A) :
    Continuous (fun x => swap f (A x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [swap,Matrix.conjTranspose_apply]
  split_ifs
  · exact continuous_const
  · exact ((continuous_apply _).comp ((continuous_apply _).comp hA)).star
  · exact (continuous_apply _).comp ((continuous_apply _).comp hA)

theorem tick_continuous (f : Flux) (b k : ℝ) : Continuous (fun a => tick f a b k) := by
  have hp : Continuous (fun a => pulse f (blockU f a) k) := by
    unfold pulse
    exact continuous_const.add ((swap_continuous f (blockU f) (blockU_continuous f)).const_smul
      ((Real.sin (k/2):ℂ)*Complex.I))
  exact (hp.mul continuous_const).mul continuous_const

theorem tick_charpoly_eval_continuous (f : Flux) (b k : ℝ) (z : ℂ) :
    Continuous (fun a => (tick f a b k).charpoly.eval z) := by
  simp only [Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]
  exact Continuous.matrix_det (continuous_const.sub (tick_continuous f b k))

theorem physical_level_continuous (f : Flux) (b : ℝ) :
    Continuous (fun a => phase a+(phase a)⁻¹+
      phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹) := by
  have hp : Continuous phase := by unfold phase; fun_prop
  exact ((hp.add (hp.inv₀ (fun _ => Complex.exp_ne_zero _))).add continuous_const).add continuous_const

theorem phase_add_inv (a : ℝ) : phase a+(phase a)⁻¹=(2*Real.cos a:ℝ) := by
  have hs := star_eq_inv_of_norm_one (phase a) (by simp [phase,Complex.norm_exp])
  rw [← hs]
  change phase a+(starRingEnd ℂ) (phase a)=_
  rw [Complex.add_conj]
  simp [phase,Complex.exp_re]

theorem tied_wrap_controls (f : Flux) (t : ℝ) (ht : |t| < 4) :
    let a := Real.arccos (t/4)
    let b := a/(f.q:ℝ)
    phase ((f.q:ℝ)*b)=phase a ∧
      phase a+phase ((f.q:ℝ)*b) ≠ 0 ∧
      phase a*phase ((f.q:ℝ)*b) ≠ 1 ∧
      phase a+(phase a)⁻¹+phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹=(t:ℂ) := by
  dsimp
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt f.q_pos
  have hN : phase ((f.q:ℝ)*(Real.arccos (t/4)/(f.q:ℝ)))=phase (Real.arccos (t/4)) := by
    congr 1
    field_simp
  rw [hN]
  have hX : phase (Real.arccos (t/4)) ≠ 0 := Complex.exp_ne_zero _
  have ht' : -1 < t/4 ∧ t/4 < 1 := by rw [abs_lt] at ht; constructor <;> linarith
  have hsin : 0 < Real.sin (Real.arccos (t/4)) := Real.sin_pos_of_pos_of_lt_pi
    (Real.arccos_pos.mpr ht'.2) (Real.arccos_lt_pi.mpr ht'.1)
  refine ⟨rfl,?_,?_,?_⟩
  · simpa only [← two_mul] using mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) hX
  · intro h
    have hi : phase (Real.arccos (t/4))=(phase (Real.arccos (t/4)))⁻¹ := by
      apply mul_right_cancel₀ hX
      rw [h,inv_mul_cancel₀ hX]
    have hs := star_eq_inv_of_norm_one (phase (Real.arccos (t/4)))
      (by simp [phase,Complex.norm_exp])
    have him := congrArg Complex.im (hi.trans hs.symm)
    simp [phase,Complex.exp_im] at him
    linarith
  · calc
      _ = 2*(phase (Real.arccos (t/4))+(phase (Real.arccos (t/4)))⁻¹) := by ring
      _ = _ := by
        rw [phase_add_inv,Real.cos_arccos ht'.1.le ht'.2.le]
        push_cast
        ring

theorem D_analytic (f : Flux) (u z : ℂ) (hz : z ≠ 0) : AnalyticAt ℂ (D f u) z := by
  unfold D transfer
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
  exact (ordered_analytic (fun w => Frow f u w (-1)) z
    (fun n i j => row_analytic f u (-1) z n hz i j) f.q 0 0).add
      (ordered_analytic (fun w => Frow f u w (-1)) z
        (fun n i j => row_analytic f u (-1) z n hz i j) f.q 1 1)

end HarperSquare.RowProofs
