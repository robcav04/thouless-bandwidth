import HarperSquare.Core
import HarperSquare.FoldProofs.CompactBranches
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Calculus.FDeriv.Measurable

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem intervalDensity_eq_sum (F : ℝ → ℝ) (a b y : ℝ) {ι : Type*} [Fintype ι]
    (e : ι → ℝ) (he : ∀ i, e i ∈ Icc a b ∧ F (e i)=y)
    (hinj : Function.Injective e) (hex : intervalFibre F a b y=Set.range e) :
    intervalDensity F a b y=∑ i, |(deriv F (e i))⁻¹| := by
  classical
  let φ : ι → intervalFibre F a b y := fun i => ⟨e i,he i⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun i j hij => hinj (congrArg Subtype.val hij),?_⟩
    intro E
    have hmem : E.val ∈ Set.range e := hex.subset E.property
    obtain ⟨i,hi⟩ := hmem
    exact ⟨i,Subtype.ext hi⟩
  have hh := (Equiv.ofBijective φ hbij).tsum_eq (fun E : intervalFibre F a b y => |(deriv F E.val)⁻¹|)
  simpa only [intervalDensity,Equiv.ofBijective_apply,φ,tsum_fintype] using hh.symm

theorem compact_coarea_chart (F : ℝ → ℝ) (hF : AnalyticOnNhd ℝ F univ)
    (a b : ℝ) {ι : Type*} [Fintype ι] (V : Set ℝ) (hVo : IsOpen V) (e : ι → ℝ → ℝ)
    (hb : ∀ y ∈ V, (∀ i, AnalyticAt ℝ (e i) y) ∧
      (∀ i, e i y ∈ Ioo a b ∧ F (e i y)=y) ∧ Function.Injective (fun i => e i y) ∧
      intervalFibre F a b y=Set.range (fun i => e i y))
    (s : Set ℝ) (hs : MeasurableSet s) (hsV : s ⊆ V) :
    Measure.map F (volume.restrict (Icc a b)) s=densityMeasure (intervalDensity F a b) s := by
  classical
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x (mem_univ x)).continuousAt
  have hl (i : ι) (y : ℝ) (hy : y ∈ V) : (F ∘ e i) =ᶠ[𝓝 y] id := by
    filter_upwards [hVo.mem_nhds hy] with z hz
    exact (hb z hz).2.1 i |>.2
  have hd (i : ι) (y : ℝ) (hy : y ∈ V) : deriv (e i) y=(deriv F (e i y))⁻¹ := by
    have hh := ((hF (e i y) (mem_univ _)).differentiableAt.hasDerivAt.comp y
      ((hb y hy).1 i).differentiableAt.hasDerivAt).congr_of_eventuallyEq (hl i y hy).symm
    have he := hh.unique (hasDerivAt_id y)
    have hn : deriv F (e i y) ≠ 0 := by intro hz; rw [hz,zero_mul] at he; exact zero_ne_one he
    rw [← one_div]
    apply (eq_div_iff hn).mpr
    simpa only [mul_comm] using he
  have hinj (i : ι) : InjOn (e i) s := by
    intro y hy z hz heq
    have h := congrArg F heq
    rwa [(hb y (hsV hy)).2.1 i |>.2,(hb z (hsV hz)).2.1 i |>.2] at h
  have hcont (i : ι) : ContinuousOn (e i) s := fun y hy =>
    ((hb y (hsV hy)).1 i).continuousAt.continuousWithinAt
  have hpre : F ⁻¹' s ∩ Icc a b = ⋃ i, e i '' s := by
    ext E
    constructor
    · rintro ⟨hE,hEK⟩
      have hroot : E ∈ intervalFibre F a b (F E) := ⟨hEK,rfl⟩
      rw [(hb (F E) (hsV hE)).2.2.2] at hroot
      obtain ⟨i,hi⟩ := hroot
      exact mem_iUnion.mpr ⟨i,⟨_,hE,hi⟩⟩
    · rintro ⟨_,⟨i,rfl⟩,y,hy,rfl⟩
      have hh := (hb y (hsV hy)).2.1 i
      exact ⟨by change F (e i y) ∈ s; rw [hh.2]; exact hy,⟨hh.1.1.le,hh.1.2.le⟩⟩
  have hdis : Pairwise (fun i j => Disjoint (e i '' s) (e j '' s)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro E ⟨y,hy,hiy⟩ ⟨z,hz,hjz⟩
    have heq : e i y=e j z := hiy.trans hjz.symm
    have h := congrArg F heq
    rw [(hb y (hsV hy)).2.1 i |>.2,(hb z (hsV hz)).2.1 j |>.2] at h
    subst z
    exact hij ((hb y (hsV hy)).2.2.1 heq)
  have hvol (i : ι) : volume (e i '' s)=∫⁻ y in s, ENNReal.ofReal |deriv (e i) y| := by
    simpa using lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun y hy => ((hb y (hsV hy)).1 i).differentiableAt.hasDerivAt.hasDerivWithinAt)
      (hinj i) (fun _ => (1:ℝ≥0∞))
  have hg (y : ℝ) (hy : y ∈ s) : ENNReal.ofReal (intervalDensity F a b y)=
      ∑ i, ENNReal.ofReal |deriv (e i) y| := by
    rw [intervalDensity_eq_sum F a b y (fun i => e i y)
      (fun i => ⟨⟨((hb y (hsV hy)).2.1 i).1.1.le,((hb y (hsV hy)).2.1 i).1.2.le⟩,
        ((hb y (hsV hy)).2.1 i).2⟩) (hb y (hsV hy)).2.2.1 (hb y (hsV hy)).2.2.2]
    simp_rw [← hd _ y (hsV hy)]
    exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)
  rw [Measure.map_apply hc.measurable hs,Measure.restrict_apply (hc.measurable hs),hpre,
    measure_iUnion hdis (fun i => hs.image_of_continuousOn_injOn (hcont i) (hinj i)),tsum_fintype]
  simp_rw [hvol]
  rw [densityMeasure,withDensity_apply _ hs,lintegral_congr_ae (ae_restrict_of_forall_mem hs hg),
    lintegral_finsetSum]
  intro i hi
  exact (continuous_abs.measurable.comp (measurable_deriv (e i))).ennreal_ofReal

end HarperSquare.FoldProofs
