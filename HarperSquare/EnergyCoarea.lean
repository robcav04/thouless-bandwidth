import HarperSquare.EnergyAnalysis
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Compactness.Lindelof

noncomputable section
open scoped ENNReal NNReal Topology
open MeasureTheory Filter Set Polynomial
namespace HarperSquare

/-- The inverse chart also inverts the level map on an open energy neighbourhood. -/
theorem energy_inverse_chart (f : Flux) (x E : ℝ) (hE : (P f).eval E = 4*x)
    (hd : (P f).derivative.eval E ≠ 0) :
    ∃ (e : ℝ → ℝ) (U : Set ℝ), e x = E ∧ AnalyticAt ℝ e x ∧
      ((fun y => (P f).eval (e y)) =ᶠ[𝓝 x] (fun y => 4*y)) ∧
      IsOpen U ∧ E ∈ U ∧ ∀ z ∈ U, e ((P f).eval z/4) = z := by
  have ha : AnalyticAt ℝ (fun E => (P f).eval E) E := analyticAt_id.aeval_polynomial _
  have hd' : deriv (fun E => (P f).eval E) E ≠ 0 := by simpa using hd
  let inv := ha.hasStrictDerivAt.localInverse _ _ _ hd'
  have hl : ∀ᶠ z in 𝓝 E, inv ((P f).eval z) = z :=
    ha.hasStrictDerivAt.eventually_left_inverse hd'
  obtain ⟨U, hU, hUo, hEU⟩ := eventually_nhds_iff.mp hl
  have hai : AnalyticAt ℝ inv (4*x) := by
    rw [← hE]
    exact ha.analyticAt_localInverse hd'
  have hr : ∀ᶠ t in 𝓝 (4*x), (P f).eval (inv t) = t := by
    rw [← hE]
    exact ha.hasStrictDerivAt.eventually_right_inverse hd'
  refine ⟨fun y => inv (4*y), U, ?_, hai.comp (analyticAt_const.mul analyticAt_id),
    (continuous_const.mul continuous_id).continuousAt.tendsto.eventually hr, hUo, hEU, ?_⟩
  · change inv (4*x) = E
    rw [← hE]
    exact hl.self_of_nhds
  · intro z hz
    change inv (4*((P f).eval z/4)) = z
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact hU z hz

/-- Away from critical values every real root is captured by one of the local inverse charts.
Closedness of polynomial evaluation prevents additional real roots arriving from infinity. -/
theorem energy_regular_branches (f : Flux) (hdeg : (P f).natDegree = f.q)
    (x : ℝ) (hreg : ∀ E ∈ levelRoots f x, (P f).derivative.eval E ≠ 0) :
    ∃ b : (levelRoots f x) → ℝ → ℝ,
      (∀ i, b i x = i.val) ∧ (∀ i, AnalyticAt ℝ (b i) x) ∧
      ∀ᶠ y in 𝓝 x, (∀ i, (P f).eval (b i y) = 4*y) ∧
        Function.Injective (fun i => b i y) ∧
        levelRoots f y = Finset.univ.image (fun i => b i y) := by
  classical
  have hc : ∀ i : levelRoots f x, ∃ (e : ℝ → ℝ) (U : Set ℝ),
      e x = i.val ∧ AnalyticAt ℝ e x ∧
      ((fun y => (P f).eval (e y)) =ᶠ[𝓝 x] (fun y => 4*y)) ∧
      IsOpen U ∧ i.val ∈ U ∧ ∀ z ∈ U, e ((P f).eval z/4) = z := by
    intro i
    exact energy_inverse_chart f x i.val
      ((energy_mem_levelRoots_iff f hdeg x _).mp i.property) (hreg _ i.property)
  choose b U hb hba hbl hUo hUi hUl using hc
  let W := ⋃ i, U i
  have hWo : IsOpen W := isOpen_iUnion hUo
  have hex : 4*x ∉ (P f).eval '' Wᶜ := by
    rintro ⟨E, hEW, hE⟩
    have hi : E ∈ levelRoots f x := (energy_mem_levelRoots_iff f hdeg x E).mpr hE
    exact hEW (mem_iUnion.mpr ⟨⟨E, hi⟩, hUi ⟨E, hi⟩⟩)
  have hnear : ∀ᶠ y in 𝓝 x, 4*y ∉ (P f).eval '' Wᶜ :=
    ((P f).isClosedMap_eval Wᶜ hWo.isClosed_compl).isOpen_compl.mem_nhds hex |>
      (continuous_const.mul continuous_id).continuousAt.tendsto.eventually
  have hpair : ∀ i j : levelRoots f x, ∀ᶠ y in 𝓝 x, b i y = b j y → i = j := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have hne : b i x ≠ b j x := by
      rw [hb i, hb j]
      exact fun h => hij (Subtype.ext h)
    exact (((hba i).continuousAt.ne_iff_eventually_ne (hba j).continuousAt).mp hne).mono
      fun _ hy h => False.elim (hy h)
  refine ⟨b, hb, hba, ?_⟩
  filter_upwards [hnear, eventually_all.mpr hbl,
    eventually_all.mpr fun i => eventually_all.mpr (hpair i)] with y hy hl hp
  have hinj : Function.Injective (fun i => b i y) := fun i j hij => hp i j hij
  have hset : levelRoots f y = Finset.univ.image (fun i => b i y) := by
    ext E
    constructor
    · intro hE
      have hlev := (energy_mem_levelRoots_iff f hdeg y E).mp hE
      have hEW : E ∈ W := by
        by_contra h
        exact hy ⟨E, h, hlev⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hEW
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_univ _, ?_⟩
      have := hUl i E hi
      rwa [hlev, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at this
    · intro hE
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
      exact (energy_mem_levelRoots_iff f hdeg y _).mpr (hl i)
  exact ⟨hl, hinj, hset⟩

theorem density_regular_branches (f : Flux) (hdeg : (P f).natDegree = f.q)
    (x : ℝ) (hreg : ∀ E ∈ levelRoots f x, (P f).derivative.eval E ≠ 0) :
    ∃ b : (levelRoots f x) → ℝ → ℝ,
      (∀ i, b i x = i.val) ∧ (∀ i, AnalyticAt ℝ (b i) x) ∧
      (g f) =ᶠ[𝓝 x] (fun y => ∑ i, rootWeight f (b i y)) := by
  classical
  obtain ⟨b, hb, hba, heq⟩ := energy_regular_branches f hdeg x hreg
  refine ⟨b, hb, hba, heq.mono fun y hy => ?_⟩
  unfold g
  rw [hy.2.2, Finset.sum_image (by intro i hi j hj hij; exact hy.2.1 hij)]

/-- Regular values have analytic root-sum density, including exterior levels. -/
theorem density_analytic_regular (f : Flux) (hdeg : (P f).natDegree = f.q)
    (x : ℝ) (hreg : ∀ E ∈ levelRoots f x, (P f).derivative.eval E ≠ 0) :
    AnalyticAt ℝ (g f) x := by
  obtain ⟨b, hb, hba, heq⟩ := density_regular_branches f hdeg x hreg
  have ha : AnalyticAt ℝ (fun y => ∑ i, rootWeight f (b i y)) x := by
    apply Finset.analyticAt_fun_sum
    intro i hi
    have hr := rootWeight_analytic f i.val (hreg _ i.property)
    rw [← hb i] at hr
    exact hr.comp (hba i)
  exact ha.congr heq.symm

/-- Only finitely many levels fail to be regular. The totalized values at these levels
do not affect measurability or the Lebesgue change of variables. -/
theorem density_measurable (f : Flux) (hdeg : (P f).natDegree = f.q) : Measurable (g f) := by
  classical
  let C : Set ℝ := (fun E => (P f).eval E/4) '' {E | (P f).derivative.eval E = 0}
  have hd : (P f).derivative ≠ 0 := by
    intro hz
    have h := Polynomial.eq_C_of_derivative_eq_zero hz
    have hh := congrArg Polynomial.natDegree h
    rw [hdeg, natDegree_C] at hh
    exact (Nat.ne_of_gt f.q_pos) hh
  have hCf : C.Finite := (Polynomial.finite_setOfPred_isRoot hd).image _
  apply ContinuousOn.measurable_of_countable_compl (s := Cᶜ) _ (by simpa using hCf.countable)
  intro x hx
  apply (density_analytic_regular f hdeg x ?_).continuousAt.continuousWithinAt
  intro E hE hzero
  exact hx ⟨E, hzero, by
    change (P f).eval E/4 = x
    rw [(energy_mem_levelRoots_iff f hdeg x E).mp hE]
    ring⟩

/-- A regular value admits one open neighbourhood on which all inverse branches
are analytic and enumerate the real fibre without repetitions. -/
theorem energy_regular_neighbourhood (f : Flux) (hdeg : (P f).natDegree = f.q)
    (x : ℝ) (hreg : ∀ E ∈ levelRoots f x, (P f).derivative.eval E ≠ 0) :
    ∃ (V : Set ℝ) (b : levelRoots f x → ℝ → ℝ), IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, (∀ i, AnalyticAt ℝ (b i) y) ∧
        (∀ i, (P f).eval (b i y) = 4*y) ∧ Function.Injective (fun i => b i y) ∧
        levelRoots f y = Finset.univ.image (fun i => b i y) := by
  classical
  obtain ⟨b, hb, hba, hbl⟩ := energy_regular_branches f hdeg x hreg
  have hnear := (eventually_all.mpr fun i => (hba i).eventually_analyticAt).and hbl
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.mp hnear
  exact ⟨V, b, hVo, hxV, fun y hy => hV y hy⟩

/-- The Jacobian identity on a neighbourhood carrying the full family of real inverse branches. -/
theorem energy_coarea_chart (f : Flux) (hdeg : (P f).natDegree = f.q)
    {ι : Type*} [Fintype ι] (V : Set ℝ) (hVo : IsOpen V) (b : ι → ℝ → ℝ)
    (hb : ∀ y ∈ V, (∀ i, AnalyticAt ℝ (b i) y) ∧
      (∀ i, (P f).eval (b i y) = 4*y) ∧ Function.Injective (fun i => b i y) ∧
      levelRoots f y = Finset.univ.image (fun i => b i y))
    (s : Set ℝ) (hs : MeasurableSet s) (hsV : s ⊆ V) :
    energyMeasure f s = densityMeasure (g f) s := by
  classical
  have hl (i : ι) (y : ℝ) (hy : y ∈ V) :
      (fun z => (P f).eval (b i z)) =ᶠ[𝓝 y] (fun z => 4*z) := by
    filter_upwards [hVo.mem_nhds hy] with z hz
    exact (hb z hz).2.1 i
  have hd (i : ι) (y : ℝ) (hy : y ∈ V) :
      deriv (b i) y = 4/(P f).derivative.eval (b i y) :=
    prop1_inverse_branch_first f (b i) y ((hb y hy).1 i).differentiableAt (hl i y hy)
  have hinj (i : ι) : InjOn (b i) s := by
    intro y hy z hz heq
    have h := congrArg (fun E => (P f).eval E) heq
    rw [(hb y (hsV hy)).2.1 i, (hb z (hsV hz)).2.1 i] at h
    linarith
  have hcont (i : ι) : ContinuousOn (b i) s := fun y hy =>
    ((hb y (hsV hy)).1 i).continuousAt.continuousWithinAt
  have hpre : (fun E => (P f).eval E/4) ⁻¹' s = ⋃ i, b i '' s := by
    ext E
    constructor
    · intro hE
      have hroot : E ∈ levelRoots f ((P f).eval E/4) :=
        (energy_mem_levelRoots_iff f hdeg _ _).mpr (by ring)
      rw [(hb _ (hsV hE)).2.2.2] at hroot
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hroot
      exact mem_iUnion.mpr ⟨i, ⟨_, hE, hi⟩⟩
    · rintro ⟨_, ⟨i, rfl⟩, y, hy, rfl⟩
      change (P f).eval (b i y)/4 ∈ s
      simpa [(hb y (hsV hy)).2.1 i] using hy
  have hdis : Pairwise (fun i j => Disjoint (b i '' s) (b j '' s)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro E ⟨y, hy, hiy⟩ ⟨z, hz, hjz⟩
    have heq : b i y = b j z := hiy.trans hjz.symm
    have h := congrArg (fun E => (P f).eval E) heq
    rw [(hb y (hsV hy)).2.1 i, (hb z (hsV hz)).2.1 j] at h
    have hyz : y = z := by linarith
    subst z
    exact hij ((hb y (hsV hy)).2.2.1 heq)
  have hvol (i : ι) : volume (b i '' s) = ∫⁻ y in s, ENNReal.ofReal |deriv (b i) y| := by
    simpa using lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun y hy => ((hb y (hsV hy)).1 i).differentiableAt.hasDerivAt.hasDerivWithinAt)
      (hinj i) (fun _ => (1 : ℝ≥0∞))
  have hg (y : ℝ) (hy : y ∈ s) :
      ENNReal.ofReal (g f y) = ENNReal.ofReal ((f.q:ℝ)/4) *
        ∑ i, ENNReal.ofReal |deriv (b i) y| := by
    have hweights (i : ι) : rootWeight f (b i y) = ((f.q:ℝ)/4)*|deriv (b i) y| := by
      rw [rootWeight, hd i y (hsV hy), abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
      ring
    unfold g
    rw [(hb y (hsV hy)).2.2.2, Finset.sum_image
      (by intro i hi j hj hij; exact (hb y (hsV hy)).2.2.1 hij)]
    simp_rw [hweights]
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  rw [energyMeasure, Measure.smul_apply, Measure.map_apply
    ((P f).continuous.div_const 4).measurable hs, smul_eq_mul,
    hpre, measure_iUnion hdis (fun i => hs.image_of_continuousOn_injOn (hcont i) (hinj i)),
    tsum_fintype]
  simp_rw [hvol]
  rw [densityMeasure, withDensity_apply _ hs]
  rw [lintegral_congr_ae (ae_restrict_of_forall_mem hs hg),
    lintegral_const_mul'' _ (by exact
      (Finset.measurable_sum Finset.univ fun i _ => (continuous_abs.measurable.comp (measurable_deriv (b i))).ennreal_ofReal).aemeasurable),
    lintegral_finsetSum]
  intro i hi
  exact (continuous_abs.measurable.comp (measurable_deriv (b i))).ennreal_ofReal

/-- Finite sets of levels have finite preimages under the nonconstant energy polynomial. -/
theorem energy_finite_preimage (f : Flux) (hdeg : (P f).natDegree = f.q)
    (s : Set ℝ) (hs : s.Finite) : ((fun E => (P f).eval E/4) ⁻¹' s).Finite := by
  classical
  apply hs.preimage'
  intro x hx
  have heq : (fun E => (P f).eval E/4) ⁻¹' {x} = (levelRoots f x : Set ℝ) := by
    ext E
    simp only [mem_preimage, mem_singleton_iff, Finset.mem_coe,
      energy_mem_levelRoots_iff f hdeg]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact Finset.finite_toSet _

/-- The polynomial pushforward has no mass on finite sets of levels. -/
theorem energyMeasure_finite_null (f : Flux) (hdeg : (P f).natDegree = f.q)
    (s : Set ℝ) (hs : s.Finite) : energyMeasure f s = 0 := by
  rw [energyMeasure, Measure.smul_apply, Measure.map_apply
    ((P f).continuous.div_const 4).measurable hs.measurableSet,
    (energy_finite_preimage f hdeg s hs).measure_zero volume, smul_zero]

/-- The global one-dimensional coarea identity. Critical levels and their fibres are finite;
on their complement the identity is the sum of the ordinary inverse-branch Jacobians. -/
theorem energy_coarea_of_degree (f : Flux) (hdeg : (P f).natDegree = f.q) :
    energyMeasure f = densityMeasure (g f) := by
  classical
  let C : Set ℝ := (fun E => (P f).eval E/4) '' {E | (P f).derivative.eval E = 0}
  have hd : (P f).derivative ≠ 0 := by
    intro hz
    have h := Polynomial.eq_C_of_derivative_eq_zero hz
    have hh := congrArg Polynomial.natDegree h
    rw [hdeg, natDegree_C] at hh
    exact (Nat.ne_of_gt f.q_pos) hh
  have hCf : C.Finite := (Polynomial.finite_setOfPred_isRoot hd).image _
  have hc₁ : energyMeasure f C = 0 := energyMeasure_finite_null f hdeg C hCf
  have hc₂ : densityMeasure (g f) C = 0 :=
    (withDensity_absolutelyContinuous volume (fun x => ENNReal.ofReal (g f x)))
      (hCf.measure_zero volume)
  have hlocal : ∀ x : ↥(Cᶜ), ∃ V : Set ℝ, IsOpen V ∧ x.val ∈ V ∧
      (energyMeasure f).restrict V = (densityMeasure (g f)).restrict V := by
    intro x
    have hreg : ∀ E ∈ levelRoots f x.val, (P f).derivative.eval E ≠ 0 := by
      intro E hE hzero
      exact x.property ⟨E, hzero, by
        change (P f).eval E/4 = x.val
        rw [(energy_mem_levelRoots_iff f hdeg _ _).mp hE]
        ring⟩
    obtain ⟨V, b, hVo, hxV, hb⟩ := energy_regular_neighbourhood f hdeg x.val hreg
    refine ⟨V, hVo, hxV, (Measure.restrict_congr_meas hVo.measurableSet).mpr ?_⟩
    intro s hsV hs
    exact energy_coarea_chart f hdeg V hVo b hb s hs hsV
  choose V hVo hxV hVeq using hlocal
  have : Nonempty ↥(Cᶜ) := let ⟨x, hx⟩ := hCf.exists_notMem; ⟨⟨x, hx⟩⟩
  have hcover : Cᶜ ⊆ ⋃ x, V x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨c, hc⟩ := (HereditarilyLindelofSpace.isLindelof Cᶜ).indexed_countable_subcover V hVo hcover
  have hregular : (energyMeasure f).restrict Cᶜ = (densityMeasure (g f)).restrict Cᶜ :=
    Measure.restrict_congr_mono hc (Measure.restrict_iUnion_congr.mpr fun n => hVeq (c n))
  have hcritical : (energyMeasure f).restrict C = (densityMeasure (g f)).restrict C := by
    rw [Measure.restrict_eq_zero.mpr hc₁, Measure.restrict_eq_zero.mpr hc₂]
  have htotal := Measure.restrict_union_congr.mpr ⟨hregular, hcritical⟩
  simpa using htotal

/-- Test-function formulation of the polynomial coarea identity. The measure-theoretic
integral identities also respect Lean's totalized convention for nonintegrable functions. -/
theorem energy_coarea_test_of_degree (f : Flux) (hdeg : (P f).natDegree = f.q)
    (Φ : ℝ → ℝ) (hΦ : Continuous Φ) :
    (∫ x, Φ x*g f x) = ((f.q:ℝ)/4)*∫ E, Φ ((P f).eval E/4) := by
  have hn (x : ℝ) : 0 ≤ g f x :=
    Finset.sum_nonneg fun e _ => div_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hm := (density_measurable f hdeg).ennreal_ofReal
  have hi := integral_withDensity_eq_integral_toReal_smul (μ := volume) hm
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top) Φ
  have hformula : (∫ x, Φ x*g f x) = ∫ x, Φ x ∂densityMeasure (g f) := by
    simpa only [densityMeasure, ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_comm] using hi.symm
  rw [hformula, ← energy_coarea_of_degree f hdeg, energyMeasure,
    integral_smul_measure, integral_map ((P f).continuous.div_const 4).measurable.aemeasurable
      hΦ.aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

end HarperSquare

