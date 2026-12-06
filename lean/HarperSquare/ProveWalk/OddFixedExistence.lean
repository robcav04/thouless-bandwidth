import HarperSquare.ProveWalk.LargeZTrace
import HarperSquare.ProveWalk.TraceGrowth
import HarperSquare.ProveWalk.FiniteFixedTuning
import HarperSquare.ProveWalk.LevelCriticalPoints

/-! Proposition 7.3 Step 1, odd q: hold z/zOdd real,
positive and large. The two end traces straddle the target level;
continuity on the upper unit semicircle gives an interior fixed point.
The finite critical-z exclusion makes it regular. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma odd_trace_endpoint_growth (f : Flux) (hq : Odd f.q) :
    Tendsto (fun R : ℝ => (D f 1 (zOdd f*(R:ℂ))).re) atTop atTop ∧
      ∀ b : ℝ, ∀ᶠ R : ℝ in atTop, (D f (-1) (zOdd f*(R:ℂ))).re < b := by
  have hroot := (Preprint.odd_reflection_phase f hq).1
  have hζ : zOdd f ≠ 0 := by
    intro he
    rw [he,zero_pow f.q_pos.ne'] at hroot
    norm_num at hroot
  have hcP : (((1:ℂ)+1⁻¹)*zOdd f)^f.q = Complex.ofReal ((2:ℝ)^f.q) := by
    norm_num [mul_pow,hroot]
  have hcM : (((-1:ℂ)+(-1)⁻¹)*zOdd f)^f.q = -Complex.ofReal ((2:ℝ)^f.q) := by
    norm_num [mul_pow,hroot,hq.neg_pow]
  have hP := large_z_trace_limit f 1 (zOdd f) hζ
  rw [hcP] at hP
  have hM := large_z_trace_limit f (-1) (zOdd f) hζ
  rw [hcM] at hM
  refine ⟨complex_scaled_real_positive_atTop _ f.q f.q_pos _ (by exact pow_pos (by norm_num) _) hP,?_⟩
  exact complex_scaled_real_negative _ f.q f.q_pos _ (by
    simp only [Complex.neg_re,Complex.ofReal_re]
    exact neg_neg_of_pos (pow_pos (by norm_num : (0:ℝ)<2) _)) hM

lemma odd_fixed_germ_exists (f : Flux) (x : ℝ) (hq : Odd f.q) (hx : 0 < |x| ∧ |x| < 1) :
    ∃ germ : Preprint.LevelGerm f x, Preprint.FixedGerm germ := by
  obtain ⟨bad,hbad⟩ := exists_finite_critical_z f x hx.2
  obtain ⟨hP,hM⟩ := odd_trace_endpoint_growth f hq
  have hζpow := (Preprint.odd_reflection_phase f hq).1
  have hζnorm : ‖zOdd f‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζpow f.q_pos.ne'
  obtain ⟨R,hRplus,hRminus,hRlarge⟩ :=
    ((hP.eventually_gt_atTop (4*x)).and ((hM (4*x)).and
      (eventually_gt_atTop ((∑ z ∈ bad, ‖z‖)+1)))).exists
  have hsum : 0 ≤ ∑ z ∈ bad, ‖z‖ := Finset.sum_nonneg (fun z hz => norm_nonneg z)
  have hRpos : 0 < R := by linarith
  let z : ℂ := zOdd f*(R:ℂ)
  have hzNorm : ‖z‖ = R := by simp only [z,norm_mul,hζnorm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hRpos,one_mul]
  have hz : z ≠ 0 := by intro he; rw [he,norm_zero] at hzNorm; linarith
  have hzbad : z ∉ bad := large_unit_multiple_avoids (zOdd f) hζnorm bad R hRlarge
  let F : ℝ → ℝ := fun θ => (D f (phase θ) z).re
  have huNorm (θ : ℝ) : ‖phase θ‖ = 1 := by simp [phase,Complex.norm_exp]
  have huNE (θ : ℝ) : phase θ ≠ 0 := by unfold phase; exact Complex.exp_ne_zero _
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hp : ContinuousAt (fun a : ℝ => (phase a,z)) θ :=
      (RowProofs.phase_hasDerivAt θ).continuousAt.prodMk continuousAt_const
    have hD : ContinuousAt (fun a : ℝ => D f (phase a) z) θ :=
      ContinuousAt.comp (f := fun a : ℝ => (phase a,z)) (g := fun p : TimePair => D f p.1 p.2)
        (x := θ) (D_joint_analytic f (phase θ,z) ⟨huNE θ,hz⟩).continuousAt hp
    exact Complex.continuous_re.continuousAt.comp hD
  have hF0 : F 0 = (D f 1 z).re := by simp [F,phase]
  have hFpi : F Real.pi = (D f (-1) z).re := by simp [F,phase,Complex.exp_pi_mul_I]
  have htarget : 4*x ∈ Ioo (F Real.pi) (F 0) := by
    rw [hFpi,hF0]
    exact ⟨hRminus,hRplus⟩
  obtain ⟨θ,hθ,hθlevel⟩ := intermediate_value_Ioo' Real.pi_pos.le hF.continuousOn htarget
  let u : ℂ := phase θ
  have huIm : 0 < u.im := by
    simpa only [u,phase,Complex.exp_ofReal_mul_I_im] using Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hfix : Preprint.complexReflection f (u,z) = (u,z) := odd_fixed_locus_point f hq u (huNorm θ) R
  have hDreal := trace_real_of_complex_fixed f u z (huNE θ) hz hfix
  have hlevelC : D f u z = Complex.ofReal (4*x) := by
    apply Complex.ext
    · exact hθlevel
    · simpa only [Complex.ofReal_im] using hDreal
  have hlevel : D f u z = (4*x:ℂ) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using hlevelC
  have hOff := nonzero_level_off_channels f x hx.1 u z (huNE θ) hz hlevel
  have hθNE := hbad u z (huNE θ) hz hOff hlevel hzbad
  have hui : u ≠ -Complex.I := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.neg_im,Complex.I_im] at hi
    linarith
  obtain ⟨germ,hg,hu0,hz0⟩ := regular_fixed_level_germ f x (u,z) ⟨huNE θ,hz⟩ hlevel hθNE hui
    (layer_disk_of_im_pos u huIm) hfix
  exact ⟨germ,hg⟩

end HarperSquare.ProveWalk
