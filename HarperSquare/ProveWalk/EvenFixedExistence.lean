import HarperSquare.ProveWalk.EvenNegativeTuning
import HarperSquare.ProveWalk.RegularFixedAnalyticGerms

/-! Proposition 7.3 Step 1: turn either even fixed-locus
tuning into an analytic moving fixed germ, retaining the prescribed
strict sign of its initial Cayley multiplier. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma even_fixed_germ_exists_sign (f : Flux) (x : ℝ) (hq : Even f.q)
    (hx : 0 < |x| ∧ |x| < 1) :
    ∃ germ : Preprint.LevelGerm f x, Preprint.FixedGerm germ ∧ AnalyticAt ℂ germ.u 0 ∧
      realSign (layerMultiplier (germ.u 0)).re = realSign (chi f*x) := by
  have hχne : chi f ≠ 0 := by
    intro he
    have hh := (even_I_power_chi f hq).2
    rw [he,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
    norm_num at hh
  have hxne : x ≠ 0 := by intro he; rw [he,abs_zero] at hx; exact (lt_irrefl 0) hx.1
  have hprod : chi f*x ≠ 0 := mul_ne_zero hχne hxne
  have hbuild (A : ℝ) (hA : 0 < A) (z : ℂ) (hz : ‖z‖ = 1)
      (hlevel : D f (Complex.I*(A:ℂ)) z = (4*x:ℂ))
      (hθ : Dtheta f (Complex.I*(A:ℂ)) z ≠ 0) :
      ∃ germ : Preprint.LevelGerm f x, Preprint.FixedGerm germ ∧ AnalyticAt ℂ germ.u 0 ∧
        germ.u 0 = Complex.I*(A:ℂ) := by
    have hu : Complex.I*(A:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne')
    have hzn : z ≠ 0 := by intro he; rw [he,norm_zero] at hz; norm_num at hz
    have him : 0 < (Complex.I*(A:ℂ)).im := by simpa using hA
    have hui : Complex.I*(A:ℂ) ≠ -Complex.I := by
      intro he
      have hi := congrArg Complex.im he
      norm_num at hi
      linarith
    obtain ⟨germ,hg,hu0,hz0,hua,hza⟩ := regular_fixed_analytic_level_germ f x (Complex.I*(A:ℂ),z)
      ⟨hu,hzn⟩ hlevel hθ hui (layer_disk_of_im_pos _ him) (even_fixed_locus_point f hq A z hz)
    exact ⟨germ,hg,hua,hu0⟩
  by_cases hpos : 0 < chi f*x
  · obtain ⟨A,hA,z,hz,hzBad,hlevel,hθ⟩ := even_positive_fixed_point f x hq hx hpos ∅
    have hAp : 0 < A := lt_trans (by norm_num) hA
    obtain ⟨germ,hg,hua,hu0⟩ := hbuild A hAp z hz hlevel hθ
    refine ⟨germ,hg,hua,?_⟩
    rw [hu0,imaginary_layer_multiplier A hAp]
    have hr : 0 < (A-1)/(A+1) := div_pos (by linarith) (by linarith)
    simp only [Complex.ofReal_re,realSign,if_pos hr,if_pos hpos]
  · have hneg : chi f*x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hprod
    obtain ⟨A,hA,hA1,z,hz,hlevel,hθ⟩ := even_negative_fixed_point f x hq hx hneg
    obtain ⟨germ,hg,hua,hu0⟩ := hbuild A hA z hz hlevel hθ
    refine ⟨germ,hg,hua,?_⟩
    rw [hu0,imaginary_layer_multiplier A hA]
    have hr : (A-1)/(A+1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    simp only [Complex.ofReal_re,realSign,if_neg (not_lt_of_ge hr.le),if_pos hr,if_neg hpos,if_pos hneg]

end HarperSquare.ProveWalk
