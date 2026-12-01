import HarperSquare.ProveSiteRes.FreeCounts
import HarperSquare.ProveSiteRes.LatticeReturns
import HarperSquare.ProveSiteRes.FreeSymmetry

noncomputable section
open scoped Topology ENNReal ComplexConjugate LaurentPolynomial
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.ProveSiteRes

def periodCover (q : ℕ) : PhaseTorus →+ PhaseTorus where
  toFun p := (q • p.1,q • p.2)
  map_zero' := by simp
  map_add' p r := by ext <;> simp [nsmul_add]

theorem periodCover_surjective (q : ℕ) (hq : 0 < q) : Function.Surjective (periodCover q) := by
  rintro ⟨u,v⟩
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective v
  have hqR : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨((((a/q:ℝ):PhaseCircle),((b/q:ℝ):PhaseCircle))),?_⟩
  apply Prod.ext <;> change q • (_:PhaseCircle) = _
  · rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ hqR]
  · rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ hqR]

theorem periodCover_preserving (q : ℕ) (hq : 0 < q) :
    MeasurePreserving (periodCover q) (circleLaw.prod circleLaw) (circleLaw.prod circleLaw) := by
  apply AddMonoidHom.measurePreserving
  · change Continuous (fun p : PhaseTorus => (q • p.1,q • p.2))
    fun_prop
  · exact periodCover_surjective q hq
  · rfl

/-- A.1 Step 1: Fourier angles of the whole-period hops qℤ² are again
independent uniform angles. -/
theorem free_scaled_law (q : ℕ) (hq : 0 < q) :
    Measure.map (fun p : ℝ × ℝ => 2*Real.cos (q*p.1)+2*Real.cos (q*p.2)) angleTorus = freeLaw := by
  have hm : Measurable circleDispersion := by
    unfold circleDispersion
    exact ((circleCos_continuous.comp continuous_fst).const_mul 2 |>.add
      ((circleCos_continuous.comp continuous_snd).const_mul 2)).measurable
  have he : Measure.map circleDispersion (circleLaw.prod circleLaw) =
      Measure.map (circleDispersion ∘ periodCover q) (circleLaw.prod circleLaw) := by
    rw [← Measure.map_map hm (periodCover_preserving q hq).measurable,
      (periodCover_preserving q hq).map_eq]
  rw [free_law_circle,he,circle_map_lift _ (hm.comp (periodCover_preserving q hq).measurable)]
  congr 1
  funext p
  simp only [Function.comp_def,circleDispersion,periodCover,circleProjection,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,← AddCircle.coe_nsmul,nsmul_eq_mul,circleCos_coe]

def formalPeriodHops (q : ℕ) : EnergyLaurent :=
  energyEastWrap^q+energyWestWrap^q+energyNorthStep^q+energySouthStep^q

theorem formal_period_action (f : Flux) :
    energyFormalAction (formalPeriodHops f.q) = Polynomial.aeval (squareHarper f) (P f) := by
  have he : east = energyCellShift 1 := rfl
  have hw : west = energyCellShift (-1) := by ext v s; rfl
  rw [prop1_operator_chambers,formalPeriodHops,map_add,map_add,map_add,map_pow,map_pow,map_pow,map_pow,
    energyFormalAction_east,energyFormalAction_west,energyFormalAction_north,energyFormalAction_south,
    he,hw,energy_north_period,energy_south_period]
  congr 2
  · simpa using energyRowShift_pow 1 f.q
  · simpa using energyRowShift_pow (-1) f.q

theorem formal_period_phase (q : ℕ) (a b : ℝ) :
    energyPhaseEval a b (formalPeriodHops q) =
      ((2*Real.cos (q*a)+2*Real.cos (q*b):ℝ):ℂ) := by
  simp only [formalPeriodHops,map_add,map_pow,energyPhaseEval_east,energyPhaseEval_west,
    energyPhaseEval_north,energyPhaseEval_south,inv_pow,← energy_phase_nat_mul]
  rw [show phase ((q:ℝ)*a)+(phase ((q:ℝ)*a))⁻¹+
      phase ((q:ℝ)*b)+(phase ((q:ℝ)*b))⁻¹ =
      (phase ((q:ℝ)*a)+(phase ((q:ℝ)*a))⁻¹)+
      (phase ((q:ℝ)*b)+(phase ((q:ℝ)*b))⁻¹) by ring,phase_pair,phase_pair]
  push_cast
  ring

/-- §2 (2.3), A.1 Step 1: Chambers acts on the origin's qℤ² sublattice
as the four free whole-period hops. Their return count is the free-square
constant Fourier coefficient. -/
theorem whole_period_returns (f : Flux) (d : ℕ) :
    ((Polynomial.aeval (squareHarper f) (P f))^d) (siteImpulse 0) (0,0) = (returnCount d:ℂ) := by
  rw [← formal_period_action,← map_pow,formal_origin_action,← energy_phase_mean]
  simp_rw [map_pow,formal_period_phase]
  let F : ℝ × ℝ → ℂ := fun p => ((2*Real.cos (f.q*p.1)+2*Real.cos (f.q*p.2):ℝ):ℂ)^d
  have hi : Integrable F angleTorus := by
    refine (integrable_const ((4:ℝ)^d)).mono'
      (show Measurable F from by dsimp [F]; fun_prop).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro p
    have hb : |2*Real.cos (f.q*p.1)+2*Real.cos (f.q*p.2)| ≤ 4 := by
      apply abs_le.mpr
      constructor <;> linarith [Real.neg_one_le_cos (f.q*p.1),Real.neg_one_le_cos (f.q*p.2),
        Real.cos_le_one (f.q*p.1),Real.cos_le_one (f.q*p.2)]
    dsimp [F]
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb d
  change (∫ a : ℝ, (∫ b : ℝ, F (a,b) ∂angleLaw) ∂angleLaw) = _
  rw [← integral_prod F hi]
  have he : (∫ p : ℝ × ℝ, F p ∂angleTorus) = ∫ s : ℝ, (s:ℂ)^d ∂freeLaw := by
    rw [← free_scaled_law f.q f.q_pos,integral_map (by fun_prop) (by fun_prop)]
  change (∫ p : ℝ × ℝ, F p ∂angleTorus) = _
  rw [he,free_moments]

end HarperSquare.ProveSiteRes
