import HarperSquare.ProveResults.RateRadialMoments

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Topology ComplexConjugate ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.EdgeSteps
open ProveResults

/-- Proposition 9.1, Steps 1--3: reality on the diameter makes every
Taylor coefficient real, not only the constant coefficient. -/
lemma disk_coefficient_real (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hr : ∀ x : ℝ, |x| < 1 → (F (x:ℂ)).im = 0) (n : ℕ) :
    (diskCoefficient F n).im = 0 := by
  rw [diskCoefficient_real_restriction F hF]
  have he : (fun x : ℝ => F (x:ℂ)) =ᶠ[𝓝 0]
      (fun x : ℝ => ((F (x:ℂ)).re:ℂ)) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |(0:ℝ)| < 1 by norm_num)] with x hx
    apply Complex.ext <;> simp [hr x hx]
  have ht : taylor (fun x : ℝ => F (x:ℂ)) n =
      taylor (fun x : ℝ => ((F (x:ℂ)).re:ℂ)) n := by
    unfold taylor
    rw [he.iteratedDeriv_eq]
  rw [ht,taylor_real_cast _ n (hF 0 (by simp)).re_ofReal.contDiffAt]
  exact Complex.ofReal_im _

def radialProbability (F : ℂ → ℂ) (a : ℝ) : Measure ProveResults.Circle :=
  AddCircle.haarAddCircle.withDensity (fun k => ENNReal.ofReal (F ((a:ℂ)*fourier 1 k)).re)

lemma radial_density_mass (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) (h0 : F 0 = 1)
    (a : ℝ) (ha : 0 ≤ a ∧ a < 1) :
    (∫ k : ProveResults.Circle, (radialMap F hF a ha k).re ∂AddCircle.haarAddCircle) = 1 := by
  have hi := circle_integrable AddCircle.haarAddCircle (radialMap F hF a ha)
  have he := radial_character_integral F hF a ha 0
  simp only [fourier_zero,ContinuousMap.one_apply,mul_one,le_refl,ite_true,
    Int.natAbs_zero,pow_zero,diskCoefficient,Nat.factorial_zero,Nat.cast_one,
    inv_one,iteratedDeriv_zero,one_mul,h0] at he
  calc
    _ = (∫ k : ProveResults.Circle, radialMap F hF a ha k ∂AddCircle.haarAddCircle).re := integral_re hi
    _ = 1 := by rw [he]; rfl

/-- Proposition 9.1, Step 3: the positive radial real part, divided by
the angular Haar normalisation, is an actual probability measure. -/
lemma radial_probability (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hp : ∀ z : ℂ, ‖z‖ < 1 → 0 < (F z).re) (h0 : F 0 = 1)
    (a : ℝ) (ha : 0 ≤ a ∧ a < 1) : IsProbabilityMeasure (radialProbability F a) := by
  have hi : Integrable (fun k : ProveResults.Circle => (radialMap F hF a ha k).re)
      AddCircle.haarAddCircle :=
    (circle_integrable AddCircle.haarAddCircle (radialMap F hF a ha)).re
  have hnonneg : ∀ k : ProveResults.Circle, 0 ≤ (F ((a:ℂ)*fourier 1 k)).re := by
    intro k
    apply (hp _ ?_).le
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1,
      fourier_point_norm,mul_one] using ha.2
  constructor
  rw [radialProbability,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻ k : ProveResults.Circle, ENNReal.ofReal (radialMap F hF a ha k).re
    ∂AddCircle.haarAddCircle) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnonneg)]
  rw [radial_density_mass F hF h0 a ha,ENNReal.ofReal_one]

/-- Proposition 9.1, Step 3: the exact n-th cosine moment of the positive
radial density. The character's real part is cos(nβ). -/
lemma radial_cosine_moment (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (a : ℝ) (ha : 0 ≤ a ∧ a < 1) (n : ℕ) (hn : 1 ≤ n) :
    (∫ k : ProveResults.Circle, (radialMap F hF a ha k).re*(fourier (n:ℤ) k).re
      ∂AddCircle.haarAddCircle) = a^n*(diskCoefficient F n).re/2 := by
  let Q := radialMap F hF a ha
  have hi : Integrable (fun k : ProveResults.Circle => Q k*fourier (n:ℤ) k) AddCircle.haarAddCircle :=
    (Q.continuous.mul (fourier (n:ℤ)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun k : ProveResults.Circle => conj (Q k*fourier (-(n:ℤ)) k))
      AddCircle.haarAddCircle :=
    (Complex.continuous_conj.comp (Q.continuous.mul (fourier (-(n:ℤ))).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hr : Integrable (fun k : ProveResults.Circle => ((Q k).re:ℂ)*fourier (n:ℤ) k)
      AddCircle.haarAddCircle :=
    ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp Q.continuous)).mul
      (fourier (n:ℤ)).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ k : ProveResults.Circle, ((Q k).re:ℂ)*fourier (n:ℤ) k ∂AddCircle.haarAddCircle) =
      conj (diskCoefficient F n*(a:ℂ)^n)/2 := by
    have hp (k : ProveResults.Circle) : ((Q k).re:ℂ)*fourier (n:ℤ) k =
        (Q k*fourier (n:ℤ) k+conj (Q k*fourier (-(n:ℤ)) k))/2 := by
      rw [fourier_neg]
      apply Complex.ext <;> simp <;> ring
    simp_rw [hp]
    rw [integral_div,integral_add hi hj,integral_conj]
    change ((∫ k : ProveResults.Circle, radialMap F hF a ha k*fourier (n:ℤ) k ∂AddCircle.haarAddCircle)+
      conj (∫ k : ProveResults.Circle, radialMap F hF a ha k*fourier (-(n:ℤ)) k ∂AddCircle.haarAddCircle))/2 = _
    rw [radial_character_integral,radial_character_integral]
    simp only [show ¬ (n:ℤ) ≤ 0 by omega,ite_false,
      show -(n:ℤ) ≤ 0 by omega,ite_true,Int.natAbs_neg,Int.natAbs_natCast,zero_add]
  have hh : (∫ k : ProveResults.Circle, (((Q k).re:ℂ)*fourier (n:ℤ) k).re
      ∂AddCircle.haarAddCircle) = (conj (diskCoefficient F n*(a:ℂ)^n)/2).re :=
    (integral_re hr).trans (congrArg Complex.re he)
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.div_ofNat_re,Complex.conj_re,← Complex.ofReal_pow,mul_comm] using hh

end HarperSquare.EdgeSteps
