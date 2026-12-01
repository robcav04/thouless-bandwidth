import HarperSquare.PreprintAxial
import HarperSquare.ProveFlow.Channels
import HarperSquare.ProveFlow.Reflections
import HarperSquare.ProveFlow.Boundary
import HarperSquare.ProveFlow.OneSiteOrbit
import HarperSquare.ProveFlow.TopologicalCharts
import HarperSquare.ProveFlow.GermAtlas
import HarperSquare.ProveFlow.ComplexStability
import HarperSquare.ProveFlow.ComplexPreservation
import HarperSquare.ProveFlow.FiniteFibers
import HarperSquare.ProveFlow.ResolvedLevel
import HarperSquare.ProveFlow.Complexification
import HarperSquare.ProveFlow.ExtendLevelGerm
import HarperSquare.PoissonSteps.ZeroLevel
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Statement layer for Lemma 6.4 and Propositions 7.1–7.3.
Meromorphic solution germs include poles of u and z. Thus the flow statement
does not discard stopped or one-channel initial states by requiring affine
coordinates to be finite there. Equality of germs separates stopped branches.
-/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare
namespace Preprint

/-- An ambient holomorphic chart and its compatible local flow on K.
The chart image may be a level set, rather than an open subset of the ambient space. -/
structure FlowChart (X : Type*) [TopologicalSpace X] where
  dim : ℕ
  source : Set X
  source_open : IsOpen source
  coord : X → (Fin dim → ℂ)
  embedding : Topology.IsEmbedding (fun p : source => coord p)
  ambient : Set (Fin dim → ℂ)
  ambient_open : IsOpen ambient
  image : coord '' source ⊆ ambient
  field : (Fin dim → ℂ) → (Fin dim → ℂ)
  holomorphic : AnalyticOnNhd ℂ field ambient
  localFlow : ℂ → X → X
  local_spec : ∀ p ∈ source, ∃ ε : ℝ, 0 < ε ∧
    (∀ t, ‖t‖ < ε → localFlow t p ∈ source) ∧
    localFlow 0 p = p ∧
    (∀ t, ‖t‖ < ε → HasDerivAt (fun s => coord (localFlow s p))
      (field (coord (localFlow t p))) t) ∧
    (∀ s t, ‖s‖+‖t‖ < ε → localFlow (s+t) p = localFlow s (localFlow t p))
  continuous : ContinuousOn (fun a : ℂ × X => localFlow a.1 a.2)
    {a | a.2 ∈ source ∧ ∃ ε : ℝ, 0 < ε ∧ ‖a.1‖ < ε ∧
      ∀ t, ‖t‖ < ε → localFlow t a.2 ∈ source}

structure GlobalComplexFlow (X : Type*) [TopologicalSpace X] where
  act : ℂ → X → X
  continuous : Continuous (fun a : ℂ × X => act a.1 a.2)
  zero : ∀ p, act 0 p = p
  add : ∀ s t p, act (s+t) p = act s (act t p)

end Preprint
namespace ProveFlow
open Preprint
open Metric
/-- Lemma 6.4(i): the local ODE at time zero transports to every regular
chart point by the addition law of the global action. -/
theorem coordinate_flow_deriv {X : Type*} [TopologicalSpace X]
    (C : FlowChart X) (Φ : GlobalComplexFlow X)
    (hΦ : ∀ p ∈ C.source, (fun t => Φ.act t p) =ᶠ[𝓝 (0:ℂ)]
      (fun t => C.localFlow t p))
    (p : X) (t : ℂ) (ht : Φ.act t p ∈ C.source) :
    HasDerivAt (fun s => C.coord (Φ.act s p)) (C.field (C.coord (Φ.act t p))) t := by
  obtain ⟨ε, hε, _, hzero, hd, _⟩ := C.local_spec (Φ.act t p) ht
  have hlocal := hd 0 (by simpa using hε)
  rw [hzero] at hlocal
  have hact : HasDerivAt (fun s => C.coord (Φ.act s (Φ.act t p)))
      (C.field (C.coord (Φ.act t p))) 0 := by
    exact hlocal.congr_of_eventuallyEq ((hΦ _ ht).fun_comp C.coord)
  have hact' : HasDerivAt (fun s => C.coord (Φ.act s (Φ.act t p)))
      (C.field (C.coord (Φ.act t p))) (t-t) := by simpa using hact
  have hsub : HasDerivAt (fun s : ℂ => s-t) (1:ℂ) t := by
    simpa only [id_eq] using (hasDerivAt_id t).sub_const t
  have hshift := hact'.scomp (h := fun s : ℂ => s-t) t hsub
  have heq : (fun s : ℂ => C.coord (Φ.act (s-t) (Φ.act t p))) =
      (fun s => C.coord (Φ.act s p)) := by
    funext s
    rw [← Φ.add, sub_add_cancel]
  simpa only [Function.comp_def, one_smul, heq] using hshift

/-- Endpoint regularity in the dual-time argument of Lemma 6.4(i). -/
theorem right_deriv_of_continuous_derivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f f' : ℝ → E) (a b : ℝ) (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hc' : ContinuousOn f' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) :
    ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t := by
  intro t ht
  by_cases hta : t = a
  · subst t
    have hp := (hc' a (left_mem_Icc.mpr hab.le)).tendsto
    rw [nhdsWithin_Icc_eq_nhdsGE hab] at hp
    have hp' : Tendsto f' (𝓝[>] a) (𝓝 (f' a)) :=
      hp.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (s := Ioo a b) (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      ((hc a (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT hab)
    apply hp'.congr'
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact (hd t ht).deriv.symm
  · exact (hd t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta),ht.2⟩).hasDerivWithinAt

/-- The left endpoint counterpart of the preceding endpoint lemma. -/
theorem left_endpoint_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ → E) (a b : ℝ) (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hc' : ContinuousOn f' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) :
    HasDerivWithinAt f (f' b) (Iic b) b := by
  have hp := (hc' b (right_mem_Icc.mpr hab.le)).tendsto
  rw [nhdsWithin_Icc_eq_nhdsLE hab] at hp
  have hp' : Tendsto f' (𝓝[<] b) (𝓝 (f' b)) :=
    hp.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  apply hasDerivWithinAt_Iic_of_tendsto_deriv
    (s := Ioo a b) (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    ((hc b (right_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsLT hab)
  apply hp'.congr'
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  exact (hd t ht).deriv.symm

/-- Lemma 6.4(i), local uniqueness along a closed parameter interval.
The one-sided endpoint derivatives are used only at interval endpoints. -/
theorem local_ode_eq_closed_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f g : ℝ → E) (V : ℝ → E → E)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (heq : f s = g s)
    (K : ℝ≥0) (S : Set E)
    (hD : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] s,
      HasDerivWithinAt f (V t (f t)) (Icc 0 1) t ∧
      HasDerivWithinAt g (V t (g t)) (Icc 0 1) t)
    (hL : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] s,
      LipschitzOnWith K (V t) S ∧ f t ∈ S ∧ g t ∈ S) :
    f =ᶠ[𝓝[Icc (0:ℝ) 1] s] g := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhdsWithin_iff.mp (hL.and hD)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ)] with t ht htδ
  have hbounds : s-δ < t ∧ t < s+δ := by
    have hh : -δ < t-s ∧ t-s < δ := by
      simpa only [Metric.mem_ball, Real.dist_eq, abs_lt] using htδ
    constructor <;> linarith [hh.1,hh.2]
  by_cases hst : s ≤ t
  · have hI : Icc s t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hs.1 ht.2
    have hlocal (r : ℝ) (hr : r ∈ Icc s t) :
        (LipschitzOnWith K (V r) S ∧ f r ∈ S ∧ g r ∈ S) ∧
        HasDerivWithinAt f (V r (f r)) (Icc 0 1) r ∧
        HasDerivWithinAt g (V r (g r)) (Icc 0 1) r := by
      apply hball ⟨?_,hI hr⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hr.1,hr.2]
    have hfr (r : ℝ) (hr : r ∈ Ico s t) :
        HasDerivWithinAt f (V r (f r)) (Ici r) r := by
      apply (hlocal r ⟨hr.1,hr.2.le⟩).2.1.mono_of_mem_nhdsWithin
      exact mem_of_superset (Icc_mem_nhdsGE (lt_of_lt_of_le hr.2 ht.2))
        (Icc_subset_Icc (hI ⟨hr.1,hr.2.le⟩).1 le_rfl)
    have hgr (r : ℝ) (hr : r ∈ Ico s t) :
        HasDerivWithinAt g (V r (g r)) (Ici r) r := by
      apply (hlocal r ⟨hr.1,hr.2.le⟩).2.2.mono_of_mem_nhdsWithin
      exact mem_of_superset (Icc_mem_nhdsGE (lt_of_lt_of_le hr.2 ht.2))
        (Icc_subset_Icc (hI ⟨hr.1,hr.2.le⟩).1 le_rfl)
    exact ODE_solution_unique_of_mem_Icc_right
      (fun r hr => (hlocal r ⟨hr.1,hr.2.le⟩).1.1)
      (fun r hr => (hlocal r hr).2.1.continuousWithinAt.mono hI)
      hfr (fun r hr => (hlocal r ⟨hr.1,hr.2.le⟩).1.2.1)
      (fun r hr => (hlocal r hr).2.2.continuousWithinAt.mono hI)
      hgr (fun r hr => (hlocal r ⟨hr.1,hr.2.le⟩).1.2.2)
      heq ⟨hst,le_rfl⟩
  · have hts : t ≤ s := (lt_of_not_ge hst).le
    have hI : Icc t s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ht.1 hs.2
    have hlocal (r : ℝ) (hr : r ∈ Icc t s) :
        (LipschitzOnWith K (V r) S ∧ f r ∈ S ∧ g r ∈ S) ∧
        HasDerivWithinAt f (V r (f r)) (Icc 0 1) r ∧
        HasDerivWithinAt g (V r (g r)) (Icc 0 1) r := by
      apply hball ⟨?_,hI hr⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hr.1,hr.2]
    have hfr (r : ℝ) (hr : r ∈ Ioc t s) :
        HasDerivWithinAt f (V r (f r)) (Iic r) r := by
      apply (hlocal r ⟨hr.1.le,hr.2⟩).2.1.mono_of_mem_nhdsWithin
      exact mem_of_superset (Icc_mem_nhdsLE (lt_of_le_of_lt ht.1 hr.1))
        (Icc_subset_Icc le_rfl (hI ⟨hr.1.le,hr.2⟩).2)
    have hgr (r : ℝ) (hr : r ∈ Ioc t s) :
        HasDerivWithinAt g (V r (g r)) (Iic r) r := by
      apply (hlocal r ⟨hr.1.le,hr.2⟩).2.2.mono_of_mem_nhdsWithin
      exact mem_of_superset (Icc_mem_nhdsLE (lt_of_le_of_lt ht.1 hr.1))
        (Icc_subset_Icc le_rfl (hI ⟨hr.1.le,hr.2⟩).2)
    exact ODE_solution_unique_of_mem_Icc_left
      (fun r hr => (hlocal r ⟨hr.1.le,hr.2⟩).1.1)
      (fun r hr => (hlocal r hr).2.1.continuousWithinAt.mono hI)
      hfr (fun r hr => (hlocal r ⟨hr.1.le,hr.2⟩).1.2.1)
      (fun r hr => (hlocal r hr).2.2.continuousWithinAt.mono hI)
      hgr (fun r hr => (hlocal r ⟨hr.1.le,hr.2⟩).1.2.2)
      heq ⟨le_rfl,hts⟩

/-- Lemma 6.4(i), dual-time integration in one chart: uniqueness identifies
curve-following with the global action at integrated velocity. -/
theorem flow_curve_integral {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : FlowChart X) (Φ : GlobalComplexFlow X)
    (hΦ : ∀ p ∈ C.source, (fun t => Φ.act t p) =ᶠ[𝓝 (0:ℂ)]
      (fun t => C.localFlow t p))
    (γ : ℝ → X) (hγ : ContinuousOn γ (Icc 0 1))
    (hin : ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ C.source)
    (a : ℝ → ℂ) (ha : ContinuousOn a (Icc 0 1))
    (hderiv : ∀ s ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun t => C.coord (γ t)) (a s • C.field (C.coord (γ s))) s) :
    Φ.act (∫ s in (0:ℝ)..1, a s) (γ 0) = γ 1 := by
  let clamp : ℝ → ℝ := fun s => min 1 (max 0 s)
  have hclamp : Continuous clamp := continuous_const.min (continuous_const.max continuous_id)
  have hclampmem (s : ℝ) : clamp s ∈ Icc (0:ℝ) 1 := by
    exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  let ae : ℝ → ℂ := a ∘ clamp
  have hae : Continuous ae := ha.comp_continuous hclamp hclampmem
  have haeeq (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ae s = a s := by
    simp [ae,clamp,max_eq_right hs.1,min_eq_right hs.2]
  let A : ℝ → ℂ := fun s => ∫ r in (0:ℝ)..s, ae r
  have hAD (s : ℝ) : HasDerivAt A (ae s) s :=
    intervalIntegral.integral_hasDerivAt_right (hae.intervalIntegrable _ _)
      hae.aestronglyMeasurable.stronglyMeasurableAtFilter hae.continuousAt
  have hAC : Continuous A := continuous_iff_continuousAt.mpr fun s => (hAD s).continuousAt
  let q : ℝ → X := fun s => Φ.act (A s) (γ 0)
  have hq : Continuous q := Φ.continuous.comp (hAC.prodMk continuous_const)
  have hc : ContinuousOn C.coord C.source :=
    continuousOn_iff_continuous_domRestrict.mpr C.embedding.continuous
  have hcoord : ContinuousOn (fun s => C.coord (γ s)) (Icc (0:ℝ) 1) := hc.comp hγ hin
  have hfield : ContinuousOn (fun s => C.field (C.coord (γ s))) (Icc (0:ℝ) 1) :=
    C.holomorphic.continuousOn.comp hcoord
      (fun s hs => C.image ⟨γ s,hin s hs,rfl⟩)
  have hrhs : ContinuousOn (fun s => a s • C.field (C.coord (γ s))) (Icc (0:ℝ) 1) :=
    ha.smul hfield
  have hright := right_deriv_of_continuous_derivative _ _ 0 1 (by norm_num) hcoord hrhs hderiv
  have hleft := left_endpoint_deriv _ _ 0 1 (by norm_num) hcoord hrhs hderiv
  have hγD (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun t => C.coord (γ t))
        (a s • C.field (C.coord (γ s))) (Icc 0 1) s := by
    by_cases hs0 : s = 0
    · subst s
      exact (hright 0 (by constructor <;> norm_num)).mono (fun _ ht => ht.1)
    by_cases hs1 : s = 1
    · subst s
      exact hleft.mono (fun _ ht => ht.2)
    exact (hderiv s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),lt_of_le_of_ne hs.2 hs1⟩).hasDerivWithinAt
  have hqD (s : ℝ) (hs : q s ∈ C.source) :
      HasDerivAt (fun t => C.coord (q t)) (ae s • C.field (C.coord (q s))) s := by
    exact (coordinate_flow_deriv C Φ hΦ (γ 0) (A s) hs).scomp (h := A) s (hAD s)
  have hloc (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hmatch : γ s = q s) :
      γ =ᶠ[𝓝[Icc (0:ℝ) 1] s] q := by
    have hqs : q s ∈ C.source := hmatch ▸ hin s hs
    have hqan : ContinuousAt (fun t => C.coord (q t)) s :=
      (hc.continuousAt (C.source_open.mem_nhds hqs)).comp hq.continuousAt
    have hqnear : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] s, q t ∈ C.source :=
      (hq.continuousAt.eventually (C.source_open.mem_nhds hqs)).filter_mono nhdsWithin_le_nhds
    have han := C.holomorphic (C.coord (γ s)) (C.image ⟨γ s,hin s hs,rfl⟩)
    obtain ⟨K,S,hS,hKS⟩ := (han.contDiffAt (n := 1)).exists_lipschitzOnWith
    let B : ℝ≥0 := ‖a s‖₊+1
    have hab : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] s, ‖a t‖₊ ≤ B := by
      have hb : ‖a s‖ < ‖a s‖+1 := by linarith
      filter_upwards [(ha s hs).norm.eventually (Iio_mem_nhds hb)] with t ht
      exact_mod_cast ht.le
    have hfs : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] s, C.coord (γ t) ∈ S :=
      (hcoord s hs).tendsto.eventually hS
    have hgs : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] s, C.coord (q t) ∈ S := by
      apply (hqan.tendsto.eventually (hmatch ▸ hS)).filter_mono nhdsWithin_le_nhds
    have hD : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] s,
        HasDerivWithinAt (fun r => C.coord (γ r))
          (a t • C.field (C.coord (γ t))) (Icc 0 1) t ∧
        HasDerivWithinAt (fun r => C.coord (q r))
          (a t • C.field (C.coord (q t))) (Icc 0 1) t := by
      filter_upwards [self_mem_nhdsWithin,hqnear] with t ht hqt
      exact ⟨hγD t ht,by simpa only [haeeq t ht] using (hqD t hqt).hasDerivWithinAt⟩
    have hL : ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] s,
        LipschitzOnWith (B*K) (fun y => a t • C.field y) S ∧
        C.coord (γ t) ∈ S ∧ C.coord (q t) ∈ S := by
      filter_upwards [hab,hfs,hgs] with t ht hft hgt
      refine ⟨?_,hft,hgt⟩
      exact ((lipschitzWith_smul (a t)).comp_lipschitzOnWith hKS).weaken
        (by gcongr)
    have he := local_ode_eq_closed_interval (fun t => C.coord (γ t)) (fun t => C.coord (q t))
      (fun t y => a t • C.field y) s hs (congrArg C.coord hmatch) (B*K) S hD hL
    filter_upwards [self_mem_nhdsWithin,hqnear,he] with t ht hqt het
    exact congrArg Subtype.val (C.embedding.injective
      (show (fun p : C.source => C.coord p) ⟨γ t,hin t ht⟩ =
        (fun p : C.source => C.coord p) ⟨q t,hqt⟩ from het))
  let S : Set (Icc (0:ℝ) 1) := {s | γ s = q s}
  have hclosed : IsClosed S := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp hγ) (hq.comp continuous_subtype_val)
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have hcoe : Tendsto (fun t : Icc (0:ℝ) 1 => (t:ℝ)) (𝓝 s) (𝓝[Icc (0:ℝ) 1] (s:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun t => t.property⟩
    exact (hloc s s.property hs).comp_tendsto hcoe
  letI : PreconnectedSpace (Icc (0:ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hnonempty : S.Nonempty := by
    refine ⟨⟨0,by constructor <;> norm_num⟩,?_⟩
    simp [S,q,A,Φ.zero]
  have hall : S = univ := (show IsClopen S from ⟨hclosed,hopen⟩).eq_univ hnonempty
  have hend : γ 1 = q 1 := by
    exact show (⟨1,by constructor <;> norm_num⟩ : Icc (0:ℝ) 1) ∈ S from hall ▸ mem_univ _
  have hA1 : A 1 = ∫ s in (0:ℝ)..1, a s := by
    apply intervalIntegral.integral_congr
    intro s hs
    exact haeeq s (by simpa using hs)
  simpa only [q,hA1] using hend.symm


section

open Preprint

variable {X : Type*} [TopologicalSpace X]

theorem chart_coord_continuous (C : FlowChart X) : ContinuousOn C.coord C.source :=
  continuousOn_iff_continuous_domRestrict.mpr C.embedding.continuous

def chart_inverse (C : FlowChart X) (p₀ : X) (y : Fin C.dim → ℂ) : X := by
  classical
  exact if hy : y ∈ range (fun p : C.source => C.coord p) then
    (C.embedding.toHomeomorph.symm ⟨y,hy⟩).val else p₀

theorem chart_inverse_source (C : FlowChart X) (p₀ : X) (y : Fin C.dim → ℂ)
    (hy : y ∈ range (fun p : C.source => C.coord p)) : chart_inverse C p₀ y ∈ C.source := by
  simp only [chart_inverse,dite_eq_left hy]
  exact (C.embedding.toHomeomorph.symm ⟨y,hy⟩).property

theorem chart_inverse_coord (C : FlowChart X) (p₀ : X) (y : Fin C.dim → ℂ)
    (hy : y ∈ range (fun p : C.source => C.coord p)) : C.coord (chart_inverse C p₀ y) = y := by
  simp only [chart_inverse,dite_eq_left hy]
  exact congrArg Subtype.val (C.embedding.toHomeomorph.apply_symm_apply ⟨y,hy⟩)

theorem chart_coord_inverse (C : FlowChart X) (p₀ p : X) (hp : p ∈ C.source) :
    chart_inverse C p₀ (C.coord p) = p := by
  have hmem : C.coord p ∈ range (fun q : C.source => C.coord q) := ⟨⟨p,hp⟩,rfl⟩
  simp only [chart_inverse,dite_eq_left hmem]
  exact congrArg Subtype.val (C.embedding.toHomeomorph.symm_apply_apply ⟨p,hp⟩)

theorem chart_inverse_continuous (C : FlowChart X) (p₀ : X) :
    ContinuousOn (chart_inverse C p₀) (range (fun p : C.source => C.coord p)) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun y : range (fun p : C.source => C.coord p) => chart_inverse C p₀ y)
  have he : (fun y : range (fun p : C.source => C.coord p) => chart_inverse C p₀ y) =
      (fun y => (C.embedding.toHomeomorph.symm y).val) := by
    funext y
    simp only [chart_inverse,dite_eq_left y.property]
  rw [he]
  exact continuous_subtype_val.comp C.embedding.toHomeomorph.symm.continuous

/-- Ambient ODE uniqueness identifies a coordinate solution with the given
local flow germ at every time (Lemma 6.4(i), overlap step). -/
theorem chart_solution_germ (C : FlowChart X) (f : ℂ → X) (S : Set ℂ) (hS : IsOpen S)
    (hmem : ∀ t ∈ S, f t ∈ C.source)
    (hD : ∀ t ∈ S, HasDerivAt (fun z => C.coord (f z)) (C.field (C.coord (f t))) t)
    (t : ℂ) (ht : t ∈ S) :
    (fun h => f (t+h)) =ᶠ[𝓝 (0:ℂ)] (fun h => C.localFlow h (f t)) := by
  obtain ⟨ε,hε,hstay,hzero,hlocal,_⟩ := C.local_spec (f t) (hmem t ht)
  have hnear : ∀ᶠ h : ℂ in 𝓝 0, t+h ∈ S :=
    (continuous_const.add continuous_id).continuousAt.tendsto.eventually
      (by simpa using hS.mem_nhds ht)
  have hball : ∀ᶠ h : ℂ in 𝓝 0, ‖h‖ < ε := by
    filter_upwards [ball_mem_nhds (0:ℂ) hε] with h hh
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hh
  have hfd : ∀ᶠ h : ℂ in 𝓝 0, HasDerivAt (fun s => C.coord (f (t+s)))
      (C.field (C.coord (f (t+h)))) h := by
    filter_upwards [hnear] with h hh
    simpa only [Function.comp_def,one_smul,id_eq] using
      (hD (t+h) hh).scomp (h := fun s : ℂ => t+s) h ((hasDerivAt_id h).const_add t)
  have hgd : ∀ᶠ h : ℂ in 𝓝 0, HasDerivAt (fun s => C.coord (C.localFlow s (f t)))
      (C.field (C.coord (C.localFlow h (f t)))) h := hball.mono fun h hh => hlocal h hh
  have hV : AnalyticAt ℂ C.field (C.coord (f t)) := C.holomorphic _
    (C.image ⟨f t,hmem t ht,rfl⟩)
  have he := local_complex_ode_unique C.field
    (fun h => C.coord (f (t+h))) (fun h => C.coord (C.localFlow h (f t)))
    (by simpa using hV) hfd hgd (by simp only [add_zero,hzero])
  filter_upwards [he,hnear,hball] with h hh hn hb
  exact congrArg Subtype.val (C.embedding.injective
    (show (fun p : C.source => C.coord p) ⟨f (t+h),hmem (t+h) hn⟩ =
      (fun p : C.source => C.coord p) ⟨C.localFlow h (f t),hstay h hb⟩ from hh))


end

section

open Preprint Set Filter Metric
open scoped Topology NNReal
variable {X : Type*} [TopologicalSpace X]

/-- A uniformly defined ambient disk becomes a flow patch on the embedded
level set, by relative closedness and uniqueness (Lemma 6.4(i)). -/
theorem chart_germ_patch_of_ball (n : ℕ) (charts : Fin n → FlowChart X)
    (j : Fin n) (p₀ : X) (hp₀ : p₀ ∈ (charts j).source)
    (O : Set (Fin (charts j).dim → ℂ))
    (hclosed : closure (range (fun p : (charts j).source => (charts j).coord p)) ∩ O ⊆
      range (fun p : (charts j).source => (charts j).coord p))
    (r R M : ℝ) (K : ℝ≥0) (hr : 0 < r) (hR : 0 < R) (hM : 0 ≤ M)
    (hRM : M*R ≤ r/2) (hRK : R*(K:ℝ) < 1)
    (hball : closedBall ((charts j).coord p₀) r ⊆ O ∩ (charts j).ambient)
    (hL : LipschitzOnWith K (charts j).field (closedBall ((charts j).coord p₀) r))
    (hB : ∀ y ∈ closedBall ((charts j).coord p₀) r, ‖(charts j).field y‖ ≤ M) :
    ∃ F : GermFlowPatch (fun i => (charts i).source) (fun i => (charts i).localFlow),
      p₀ ∈ F.initial := by
  classical
  let C := charts j
  let Y := range (fun p : C.source => C.coord p)
  have hV : AnalyticOnNhd ℂ C.field (closedBall (C.coord p₀) r) :=
    fun y hy => C.holomorphic y (hball hy).2
  obtain ⟨α,hαc,hα⟩ := complex_local_flow_of_ball_data (C.coord p₀) r R M K hr hR hM hRM hRK
    C.field hV hL hB
  have hlocal (y : Fin C.dim → ℂ) (hy : y ∈ Y) (_ : y ∈ O) :
      ∃ c : ℂ → (Fin C.dim → ℂ), c 0 = y ∧ ∀ᶠ t in 𝓝 (0:ℂ), c t ∈ Y ∧
        HasDerivAt c (C.field (c t)) t := by
    obtain ⟨p,hp⟩ := hy
    obtain ⟨ε,hε,hstay,hzero,hD,_⟩ := C.local_spec p p.property
    refine ⟨fun t => C.coord (C.localFlow t p),by simp only [hzero,hp],?_⟩
    have hb : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < ε := by
      filter_upwards [ball_mem_nhds (0:ℂ) hε] with t ht
      simpa only [mem_ball,dist_eq_norm,sub_zero] using ht
    filter_upwards [hb] with t ht
    exact ⟨⟨⟨C.localFlow t p,hstay t ht⟩,rfl⟩,hD t ht⟩
  let P : Set X := C.source ∩ C.coord ⁻¹' ball (C.coord p₀) (r/2)
  have hPo : IsOpen P := (chart_coord_continuous C).isOpen_inter_preimage C.source_open isOpen_ball
  have hpc (p : X) (hp : p ∈ P) : C.coord p ∈ closedBall (C.coord p₀) (r/2) :=
    ball_subset_closedBall hp.2
  have hpres (p : X) (hp : p ∈ P) : ∀ t ∈ ball (0:ℂ) R, α (C.coord p) t ∈ Y := by
    have hd := hα (C.coord p) (hpc p hp)
    apply complex_disk_preserves_locally_closed R hR C.field Y O hclosed hlocal _ hd.2.1
      (fun t ht => hV _ (hd.2.2.2 t ht)) (fun t ht => (hball (hd.2.2.2 t ht)).1)
    rw [hd.1]
    exact ⟨⟨p,hp.1⟩,rfl⟩
  let F : ℂ → X → X := fun t p => chart_inverse C p₀ (α (C.coord p) t)
  have hsource (p : X) (hp : p ∈ P) (t : ℂ) (ht : t ∈ ball (0:ℂ) R) :
      F t p ∈ C.source := chart_inverse_source C p₀ _ (hpres p hp t ht)
  have hcoord (p : X) (hp : p ∈ P) (t : ℂ) (ht : t ∈ ball (0:ℂ) R) :
      C.coord (F t p) = α (C.coord p) t := chart_inverse_coord C p₀ _ (hpres p hp t ht)
  have hzero (p : X) (hp : p ∈ P) : F 0 p = p := by
    dsimp only [F]
    rw [(hα (C.coord p) (hpc p hp)).1,chart_coord_inverse C p₀ p hp.1]
  have hcont : ContinuousOn (fun a : ℂ × X => F a.1 a.2) (ball 0 R ×ˢ P) := by
    have hinner : ContinuousOn (fun a : ℂ × X => (C.coord a.2,a.1)) (ball 0 R ×ˢ P) :=
      ((chart_coord_continuous C).comp continuous_snd.continuousOn (fun a ha => ha.2.1)).prodMk
        continuous_fst.continuousOn
    have hac := hαc.comp hinner (fun a ha => ⟨hpc a.2 ha.2,ha.1⟩)
    exact (chart_inverse_continuous C p₀).comp hac (fun a ha => hpres a.2 ha.2 a.1 ha.1)
  have hderiv (p : X) (hp : p ∈ P) (t : ℂ) (ht : t ∈ ball (0:ℂ) R) :
      HasDerivAt (fun z => C.coord (F z p)) (C.field (C.coord (F t p))) t := by
    rw [hcoord p hp t ht]
    apply ((hα (C.coord p) (hpc p hp)).2.1 t ht).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds ht] with z hz
    exact hcoord p hp z hz
  refine ⟨⟨P,hPo,R,hR,F,hzero,hcont,?_⟩,?_⟩
  · intro p hp t ht
    exact ⟨j,hsource p hp t ht,chart_solution_germ C (fun t => F t p) (ball 0 R)
      isOpen_ball (hsource p hp) (hderiv p hp) t ht⟩
  · exact ⟨hp₀,mem_ball_self (by linarith)⟩


end

section

open Preprint Set Filter Metric
open scoped Topology NNReal
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Shrinking an embedded chart supplies a uniform local time disk around
each initial state; compactness will make the time radius uniform globally.
This is the first sentence of the proof of Lemma 6.4(i). -/
theorem chart_germ_patch_exists (n : ℕ) (charts : Fin n → FlowChart X)
    (j : Fin n) (p₀ : X) (hp₀ : p₀ ∈ (charts j).source) :
    ∃ F : GermFlowPatch (fun i => (charts i).source) (fun i => (charts i).localFlow),
      p₀ ∈ F.initial := by
  let C := charts j
  let a := C.coord p₀
  letI : LocallyCompactSpace C.source := C.source_open.locallyCompactSpace
  obtain ⟨O,hO,haO,hclosed⟩ := embedding_locally_closed_near
    (fun p : C.source => C.coord p) C.embedding ⟨p₀,hp₀⟩
  have ha : a ∈ C.ambient := C.image ⟨p₀,hp₀,rfl⟩
  have hV : AnalyticAt ℂ C.field a := C.holomorphic a ha
  obtain ⟨K,S,hS,hL⟩ := (hV.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hN : O ∩ C.ambient ∩ S ∈ 𝓝 a :=
    inter_mem (inter_mem (hO.mem_nhds haO) (C.ambient_open.mem_nhds ha)) hS
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hN
  let r : ℝ := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : closedBall a r ⊆ O ∩ C.ambient ∩ S := by
    intro y hy
    apply hεsub
    rw [mem_ball]
    have hyd : dist y a ≤ r := mem_closedBall.mp hy
    have hre : r < ε := by change ε/2 < ε; linarith
    exact hyd.trans_lt hre
  have hLr : LipschitzOnWith K C.field (closedBall a r) := hL.mono (fun y hy => (hsub hy).2)
  let M : ℝ := ‖C.field a‖+(K:ℝ)*r
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB (y) (hy : y ∈ closedBall a r) : ‖C.field y‖ ≤ M := by
    have hdiff := hLr.dist_le_mul y hy a (mem_closedBall_self hr.le)
    rw [dist_eq_norm,dist_eq_norm] at hdiff
    have htri := norm_add_le (C.field y-C.field a) (C.field a)
    rw [sub_add_cancel] at htri
    have hd : ‖y-a‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hy
    have hm : (K:ℝ)*‖y-a‖ ≤ (K:ℝ)*r := mul_le_mul_of_nonneg_left hd K.coe_nonneg
    dsimp only [M]
    linarith
  let R : ℝ := min (r/(2*(M+1))) (1/(2*((K:ℝ)+1)))
  have hR : 0 < R := by dsimp [R]; positivity
  have hRM : M*R ≤ r/2 := by
    have hbound : R*(2*(M+1)) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    nlinarith
  have hRK : R*(K:ℝ) < 1 := by
    have hbound : R*(2*((K:ℝ)+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  exact chart_germ_patch_of_ball n charts j p₀ hp₀ O hclosed r R M K hr hR hM hRM hRK
    (fun y hy => (hsub hy).1) hLr hB


end

section

open Preprint Set Filter
open scoped Topology

/-- Lemma 6.4(i), full printed route: shrink the finite chart cover, obtain
a uniform local time disk, and subdivide complex time with small-parallelogram
uniqueness. -/
theorem global_complex_flow_from_charts {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (n : ℕ) (charts : Fin n → FlowChart X)
    (hcover : ∀ p, ∃ j, p ∈ (charts j).source)
    (hagree : ∀ i j p, p ∈ (charts i).source → p ∈ (charts j).source →
      (fun t => (charts i).localFlow t p) =ᶠ[𝓝 (0:ℂ)]
        (fun t => (charts j).localFlow t p)) :
    ∃ Φ : GlobalComplexFlow X, ∀ j p, p ∈ (charts j).source →
      (fun t => Φ.act t p) =ᶠ[𝓝 (0:ℂ)] (fun t => (charts j).localFlow t p) := by
  classical
  have hex (p : X) :
      ∃ F : GermFlowPatch (fun i => (charts i).source) (fun i => (charts i).localFlow),
        p ∈ F.initial := by
    obtain ⟨j,hj⟩ := hcover p
    exact chart_germ_patch_exists n charts j p hj
  choose F hF using hex
  obtain ⟨G,hG⟩ := uniform_local_flow_from_germ_patches
    (fun i => (charts i).source) (fun i => (charts i).localFlow) hagree F
    (fun p => ⟨p,hF p⟩)
  refine ⟨⟨G.globalAct,G.global_continuous,G.global_zero,G.global_add⟩,?_⟩
  intro j p hp
  exact (G.global_germ p).trans (hG p j hp)


end

end ProveFlow
namespace Preprint

/-- Lemma 6.4(i): finite compatible holomorphic charts on a compact Hausdorff K. -/
theorem global_complex_flow {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (n : ℕ) (charts : Fin n → FlowChart X)
    (hcover : ∀ p, ∃ j, p ∈ (charts j).source)
    (hagree : ∀ i j p, p ∈ (charts i).source → p ∈ (charts j).source →
      (fun t => (charts i).localFlow t p) =ᶠ[𝓝 (0:ℂ)]
        (fun t => (charts j).localFlow t p)) :
    ∃ Φ : GlobalComplexFlow X, ∀ j p, p ∈ (charts j).source →
      (fun t => Φ.act t p) =ᶠ[𝓝 (0:ℂ)] (fun t => (charts j).localFlow t p) := by
  exact ProveFlow.global_complex_flow_from_charts n charts hcover hagree

/-- Lemma 6.4(i), dual-time integration along a moving curve in one chart.
Subdividing a curve into charts gives the same statement by the flow addition law. -/
theorem flow_dual_time {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : FlowChart X) (Φ : GlobalComplexFlow X)
    (hΦ : ∀ p ∈ C.source, (fun t => Φ.act t p) =ᶠ[𝓝 (0:ℂ)]
      (fun t => C.localFlow t p))
    (γ : ℝ → X) (hγ : ContinuousOn γ (Icc 0 1))
    (hin : ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ C.source)
    (a : ℝ → ℂ) (ha : ContinuousOn a (Icc 0 1))
    (hderiv : ∀ s ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun t => C.coord (γ t)) (a s • C.field (C.coord (γ s))) s)
    (η : (Fin C.dim → ℂ) → (Fin C.dim → ℂ) →L[ℂ] ℂ)
    (hdual : ∀ s ∈ Icc (0:ℝ) 1, η (C.coord (γ s)) (C.field (C.coord (γ s))) = 1) :
    Φ.act (∫ s in (0:ℝ)..1, η (C.coord (γ s))
      (a s • C.field (C.coord (γ s)))) (γ 0) = γ 1 := by
  -- Lemma 6.4(i), final sentence: the dual form evaluates the velocity
  -- as a(s), and ODE uniqueness identifies the curve with integrated flow.
  have htime : (∫ s in (0:ℝ)..1, η (C.coord (γ s))
      (a s • C.field (C.coord (γ s)))) = ∫ s in (0:ℝ)..1, a s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := by simpa using hs
    simp only [map_smul, hdual s hs', smul_eq_mul, mul_one]
  rw [htime]
  exact ProveFlow.flow_curve_integral C Φ hΦ γ hγ hin a ha hderiv

def flowVelocity (f : Flux) (p : Pair) : Pair :=
  (Complex.I/(4*f.q)*p.1*p.2*deriv (D f p.1) p.2,
   -Complex.I/(4*f.q)*p.1*p.2*deriv (fun u => D f u p.2) p.1)

def channelRow (f : Flux) (zeroChannel : Bool) (u ϖ : ℂ) (j : ℕ) : Mat₂ ℂ :=
  if zeroChannel then !![ϖ,u+omega f^j/u;u+(omega f^j)⁻¹/u,r u^2/ϖ]
  else !![r u^2/ϖ,u+omega f^j/u;u+(omega f^j)⁻¹/u,ϖ]
def channelTrace (f : Flux) (zeroChannel : Bool) (u ϖ : ℂ) : ℂ :=
  (ordered (channelRow f zeroChannel u ϖ) f.q).trace
def orderedPolynomial (A : ℕ → Mat₂ (Polynomial ℂ)) : ℕ → Mat₂ (Polynomial ℂ)
  | 0 => 1
  | n+1 => A n*orderedPolynomial A n
def channelPolynomial (f : Flux) (zeroChannel : Bool) (u : ℂ) : Polynomial ℂ :=
  (orderedPolynomial (fun j => if zeroChannel then
      (!![X,C (u+omega f^j/u);C (u+(omega f^j)⁻¹/u),0] : Mat₂ (Polynomial ℂ))
    else !![0,C (u+omega f^j/u);C (u+(omega f^j)⁻¹/u),X]) f.q).trace

/-- Proposition 7.2, the one-channel charts and their finitely many states
over each u=±i; the nonzero level excludes the root ϖ=0. -/
theorem one_channel_charts (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (zeroChannel : Bool) (u : ℂ) (hu : u = Complex.I ∨ u = -Complex.I) :
    (channelPolynomial f zeroChannel u).Monic ∧
    (channelPolynomial f zeroChannel u).natDegree = f.q ∧
    (∀ ϖ : ℂ, ϖ ≠ 0 → channelTrace f zeroChannel u ϖ =
      (channelPolynomial f zeroChannel u).eval ϖ) ∧
    (∀ ϖ : ℂ, channelTrace f zeroChannel u ϖ = (4*x:ℂ) → ϖ ≠ 0) ∧
    (∀ ϖ : ℂ, ϖ ≠ 0 → AnalyticAt ℂ
      (fun p : Pair => channelTrace f zeroChannel p.1 p.2) (u,ϖ)) := by
  -- Proposition 7.2, Step 2: the straight channel gives the monic term ϖ^q.
  let a : ℕ → ℂ := fun j => u+omega f^j/u
  let b : ℕ → ℂ := fun j => u+(omega f^j)⁻¹/u
  let A := ProveFlow.polyChannelRow a b zeroChannel
  have hord (B : ℕ → Mat₂ (Polynomial ℂ)) (n : ℕ) :
      orderedPolynomial B n = ProveFlow.polyOrdered B n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [orderedPolynomial, ProveFlow.polyOrdered, ih]
  have hpoly : channelPolynomial f zeroChannel u = (ProveFlow.polyOrdered A f.q).trace := by
    unfold channelPolynomial
    rw [hord]
    rfl
  obtain ⟨hmonic, hdegree⟩ := ProveFlow.polyChannel_monic a b zeroChannel f.q f.q_pos
  have hu0 : u ≠ 0 := by rcases hu with rfl | rfl <;> simp
  have hr : r u = 0 := by rcases hu with rfl | rfl <;> norm_num [r, Complex.inv_I]
  have hrow (v : ℂ) (j : ℕ) :
      channelRow f zeroChannel u v j = (A j).map (Polynomial.evalRingHom v) := by
    cases zeroChannel <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      simp [channelRow, A, ProveFlow.polyChannelRow, a, b, hr]
  have heval (v : ℂ) : channelTrace f zeroChannel u v =
      (channelPolynomial f zeroChannel u).eval v := by
    rw [channelTrace, funext (hrow v), ← ProveFlow.polyOrdered_eval, hpoly]
    simp [Matrix.trace, Fin.sum_univ_two]
  -- Step 2 excludes ϖ=0: the cut row F₀ vanishes, so the whole trace is zero.
  have hcut : channelRow f zeroChannel u 0 0 = 0 := by
    have hu' : u+u⁻¹ = 0 := hr
    cases zeroChannel <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [channelRow, hr, hu']
  have hzero (n : ℕ) (hn : 0 < n) : ordered (channelRow f zeroChannel u 0) n = 0 := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · subst n; simp [ordered, hcut]
      · rw [ordered, ih (Nat.pos_of_ne_zero h), mul_zero]
  refine ⟨hpoly ▸ hmonic, hpoly ▸ hdegree, fun v _ => heval v, ?_, ?_⟩
  · intro v hv hv0
    subst v
    have htr : channelTrace f zeroChannel u 0 = 0 := by
      simp [channelTrace, hzero f.q f.q_pos]
    rw [htr] at hv
    have hx0 : x ≠ 0 := abs_pos.mp hx.1
    exact (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr hx0)) hv.symm
  · intro v hv
    -- Step 2: every row entry is holomorphic in the ambient (u,ϖ) chart.
    have hfirst : AnalyticAt ℂ (fun p : Pair => p.1) (u,v) := analyticAt_fst
    have hsecond : AnalyticAt ℂ (fun p : Pair => p.2) (u,v) := analyticAt_snd
    have hr' : AnalyticAt ℂ (fun p : Pair => r p.1) (u,v) :=
      hfirst.add (hfirst.inv hu0)
    have hrows (j : ℕ) (i k : Fin 2) :
        AnalyticAt ℂ (fun p : Pair => channelRow f zeroChannel p.1 p.2 j i k) (u,v) := by
      cases zeroChannel <;> fin_cases i <;> fin_cases k <;>
        simp only [channelRow, Bool.false_eq_true, ↓reduceIte, Matrix.of_apply]
      · exact (hr'.pow 2).div hsecond hv
      · exact hfirst.add (analyticAt_const.div hfirst hu0)
      · exact hfirst.add (analyticAt_const.div hfirst hu0)
      · exact hsecond
      · exact hsecond
      · exact hfirst.add (analyticAt_const.div hfirst hu0)
      · exact hfirst.add (analyticAt_const.div hfirst hu0)
      · exact (hr'.pow 2).div hsecond hv
    have hprod (n : ℕ) (i k : Fin 2) :
        AnalyticAt ℂ (fun p : Pair => ordered (channelRow f zeroChannel p.1 p.2) n i k) (u,v) := by
      induction n generalizing i k with
      | zero => exact analyticAt_const
      | succ n ih =>
        simp only [ordered, Matrix.mul_apply, Fin.sum_univ_two]
        exact ((hrows n i 0).mul (ih 0 k)).add ((hrows n i 1).mul (ih 1 k))
    simpa only [channelTrace, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Pi.add_def] using
      (hprod f.q 0 0).add (hprod f.q 1 1)

/-- Proposition 7.2: finite-nonzero-u escape from the torus goes only to
one of the stated channel charts, with finite nonzero limiting ϖ. -/
theorem channel_boundary_limits (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (u z : ℕ → ℂ) (u₀ : ℂ) (hu₀ : u₀ ≠ 0)
    (hu : Tendsto u atTop (𝓝 u₀))
    (heq : ∀ n, u n ≠ 0 ∧ z n ≠ 0 ∧ D f (u n) (z n) = (4*x:ℂ))
    (zeroChannel : Bool)
    (hz : Tendsto (fun n => if zeroChannel then z n else (z n)⁻¹) atTop (𝓝 0)) :
    (u₀ = Complex.I ∨ u₀ = -Complex.I) ∧
    ∃ ϖ : ℂ, ϖ ≠ 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => if zeroChannel then r (u (φ n))/z (φ n)
        else r (u (φ n))*z (φ n)) atTop (𝓝 ϖ) ∧
      (channelPolynomial f zeroChannel u₀).eval ϖ = (4*x:ℂ) := by
  -- Proposition 7.2, Step 2: use the large and small diagonal entries.
  let s : ℕ → ℂ := fun n => if zeroChannel then z n else (z n)⁻¹
  let v : ℕ → ℂ := fun n => r (u n)/s n
  let d : ℕ → ℂ := fun n => r (u n)*s n
  let a : ℕ → ℕ → ℂ := fun n j => u n+omega f^j/u n
  let b : ℕ → ℕ → ℂ := fun n j => u n+(omega f^j)⁻¹/u n
  let a₀ : ℕ → ℂ := fun j => u₀+omega f^j/u₀
  let b₀ : ℕ → ℂ := fun j => u₀+(omega f^j)⁻¹/u₀
  have hs : Tendsto s atTop (𝓝 (0:ℂ)) := hz
  have hsne (n : ℕ) : s n ≠ 0 := by
    cases zeroChannel <;> simpa [s] using (heq n).2.1
  have hr : Tendsto (fun n => r (u n)) atTop (𝓝 (r u₀)) :=
    hu.add (hu.inv₀ hu₀)
  have hd : Tendsto d atTop (𝓝 (0:ℂ)) := by simpa [d] using hr.mul hs
  have ha (j : ℕ) : Tendsto (fun n => a n j) atTop (𝓝 (a₀ j)) :=
    hu.add (tendsto_const_nhds.div hu hu₀)
  have hb (j : ℕ) : Tendsto (fun n => b n j) atTop (𝓝 (b₀ j)) :=
    hu.add (tendsto_const_nhds.div hu hu₀)
  have hrow (n j : ℕ) : Frow f (u n) (z n) (-1) j =
      ProveFlow.scalarChannel zeroChannel (a n j) (b n j) (v n) (d n) := by
    cases zeroChannel <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      simp [Frow, rowOver, ProveFlow.scalarChannel, a, b, s, v, d, r, div_eq_mul_inv]
  have htrace (n : ℕ) :
      (ordered (fun j => ProveFlow.scalarChannel zeroChannel (a n j) (b n j) (v n) (d n)) f.q).trace =
        (4*x:ℂ) := by
    simpa only [D, transfer, funext (hrow n)] using (heq n).2.2
  -- A straight diagonal term cannot escape to infinity at a fixed trace.
  obtain ⟨v₀, φ, hφ, hv₀⟩ := ProveFlow.channel_trace_subsequence zeroChannel f.q f.q_pos
    a b a₀ b₀ ha hb v d 0 (4*x) hd htrace
  have hsφ := hs.comp hφ.tendsto_atTop
  have hdφ := hd.comp hφ.tendsto_atTop
  have hvr (n : ℕ) : v n*s n = r (u n) := by
    exact div_mul_cancel₀ _ (hsne n)
  have hrzero : r u₀ = 0 := by
    have hm : Tendsto (fun n => r (u (φ n))) atTop (𝓝 (0:ℂ)) := by
      simpa only [Function.comp_apply, hvr, mul_zero] using hv₀.mul hsφ
    exact tendsto_nhds_unique (hr.comp hφ.tendsto_atTop) hm
  -- Thus r → 0, so the only finite nonzero limits are u₀ = ±i.
  have huI : u₀ = Complex.I ∨ u₀ = -Complex.I := by
    apply (sq_eq_sq_iff_eq_or_eq_neg).mp
    have hm := congrArg (fun t : ℂ => t*u₀) hrzero
    simp only [r, add_mul, inv_mul_cancel₀ hu₀, zero_mul] at hm
    rw [Complex.I_sq]
    linear_combination hm
  let B : ℕ → Mat₂ ℂ := fun j => ProveFlow.scalarChannel zeroChannel (a₀ j) (b₀ j) v₀ 0
  have hrows (j : ℕ) (i k : Fin 2) :
      Tendsto (fun n => ProveFlow.scalarChannel zeroChannel (a (φ n) j) (b (φ n) j)
        (v (φ n)) (d (φ n)) i k) atTop (𝓝 (B j i k)) := by
    have haφ := (ha j).comp hφ.tendsto_atTop
    have hbφ := (hb j).comp hφ.tendsto_atTop
    cases zeroChannel <;> fin_cases i <;> fin_cases k <;>
      simp only [B, ProveFlow.scalarChannel, Bool.false_eq_true, ↓reduceIte,
        Matrix.of_apply]
    · exact hdφ
    · exact haφ
    · exact hbφ
    · exact hv₀
    · exact hv₀
    · exact haφ
    · exact hbφ
    · exact hdφ
  have htrace₀ : (ordered B f.q).trace = (4*x:ℂ) := by
    have ht := ProveFlow.trace_ordered_tendsto _ B hrows f.q
    have ht' : Tendsto
        (fun n => (ordered (fun j => ProveFlow.scalarChannel zeroChannel
          (a (φ n) j) (b (φ n) j) (v (φ n)) (d (φ n))) f.q).trace)
        atTop (𝓝 (4*x:ℂ)) := by
      simpa only [htrace] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (4*x:ℂ)) atTop (𝓝 (4*x:ℂ)))
    exact tendsto_nhds_unique ht ht'
  -- The limiting channel cannot vanish: the cut row F₀ would then vanish.
  have hvne : v₀ ≠ 0 := by
    intro hzero
    have hr' : u₀+u₀⁻¹ = 0 := hrzero
    have hcut : B 0 = 0 := by
      cases zeroChannel <;> ext i k <;> fin_cases i <;> fin_cases k <;>
        simp [B, ProveFlow.scalarChannel, a₀, b₀, hzero, hr']
    rw [ProveFlow.ordered_zero_first B hcut f.q f.q_pos] at htrace₀
    have hxne : (4*x:ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (abs_pos.mp hx.1))
    exact hxne (by simpa using htrace₀.symm)
  have hchannel : channelTrace f zeroChannel u₀ v₀ = (ordered B f.q).trace := by
    have hrows' (j : ℕ) : channelRow f zeroChannel u₀ v₀ j = B j := by
      cases zeroChannel <;> ext i k <;> fin_cases i <;> fin_cases k <;>
        simp [channelRow, B, ProveFlow.scalarChannel, a₀, b₀, hrzero]
    simp only [channelTrace, funext hrows']
  refine ⟨huI, v₀, hvne, φ, hφ, ?_, ?_⟩
  · cases zeroChannel <;> simpa [v, s, Function.comp_def, div_eq_mul_inv] using hv₀
  · rw [← (one_channel_charts f x hx zeroChannel u₀ huI).2.2.1 v₀ hvne,
      hchannel, htrace₀]

/-- A moving elapsed-time solution germ. Poles are allowed at the base time.
Its equations hold punctured-locally, where u and z are finite and nonzero. -/
structure LevelGerm (f : Flux) (x : ℝ) where
  u : ℂ → ℂ
  z : ℂ → ℂ
  u_meromorphic : MeromorphicAt u 0
  z_meromorphic : MeromorphicAt z 0
  regular : ∀ᶠ t in 𝓝[≠] (0:ℂ),
    u t ≠ 0 ∧ z t ≠ 0 ∧ AnalyticAt ℂ u t ∧ AnalyticAt ℂ z t ∧
    D f (u t) (z t) = (4*x:ℂ) ∧
    HasDerivAt u (flowVelocity f (u t,z t)).1 t ∧
    HasDerivAt z (flowVelocity f (u t,z t)).2 t
  moving : ¬ ∃ a b : ℂ, (fun t => (u t,z t)) =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => (a,b))

structure CompleteLevelOrbit (f : Flux) (x : ℝ) where
  u : ℂ → ℂ
  z : ℂ → ℂ
  w : ℂ → ℂ
  u_meromorphic : MeromorphicNFOn u univ
  z_meromorphic : MeromorphicNFOn z univ
  w_meromorphic : MeromorphicNFOn w univ
  torus_dense : ∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s,
    u t ≠ 0 ∧ z t ≠ 0 ∧ u t ≠ -Complex.I ∧
      AnalyticAt ℂ u t ∧ AnalyticAt ℂ z t
  equation : ∀ t, u t ≠ 0 → z t ≠ 0 → AnalyticAt ℂ u t → AnalyticAt ℂ z t →
    D f (u t) (z t) = (4*x:ℂ) ∧
    HasDerivAt u (flowVelocity f (u t,z t)).1 t ∧
    HasDerivAt z (flowVelocity f (u t,z t)).2 t
  multiplier : ∀ t, AnalyticAt ℂ u t → u t ≠ -Complex.I → w t = layerMultiplier (u t)
  nonconstant : ¬ ∃ c, ∀ t, w t = c

end Preprint
namespace ProveFlow

open Preprint Set Filter
open scoped Topology

/-- Proposition 7.2, Step 3, last sentence: fixed u has a finite level fiber,
so a moving germ cannot have constant multiplier. -/
theorem moving_germ_multiplier_nonconstant (f : Flux) (x : ℝ) (hx : x ≠ 0)
    (germ : LevelGerm f x) (w : ℂ → ℂ)
    (hmult : ∀ᶠ t in 𝓝[≠] (0:ℂ), germ.u t ≠ -Complex.I ∧
      w t = layerMultiplier (germ.u t)) : ¬ ∃ c : ℂ, ∀ t, w t = c := by
  rintro ⟨c,hc⟩
  obtain ⟨t₀,ht₀⟩ := hmult.exists
  let a := germ.u t₀
  have hua : germ.u =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => a) := by
    filter_upwards [hmult] with t ht
    apply multiplier_injective _ _ ht.1 ht₀.1
    rw [← ht.2,← ht₀.2,hc t,hc t₀]
  have hcn : (4*x:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hx)
  let S : Set ℂ := {z | z ≠ 0 ∧ D f a z = (4*x:ℂ)}
  have hS : S.Finite := nonzero_level_finite_z f a (4*x) hcn
  have hzS : ∀ᶠ t in 𝓝[≠] (0:ℂ), germ.z t ∈ S := by
    filter_upwards [germ.regular,hua] with t ht hu
    exact ⟨ht.2.1,by rw [← hu]; exact ht.2.2.2.2.1⟩
  obtain ⟨b,hzb⟩ := meromorphic_finite_germ_constant germ.z germ.z_meromorphic S hS hzS
  apply germ.moving
  refine ⟨a,b,?_⟩
  filter_upwards [hua,hzb] with t ht hz
  exact Prod.ext ht hz


end ProveFlow
namespace Preprint

open ProveFlow

/-- Proposition 7.2: all moving germs, including the resolved boundary germs,
extend for every complex elapsed time; w is nonconstant and meromorphic. -/
theorem complete_level_flow (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (germ : LevelGerm f x) :
    ∃ Γ : CompleteLevelOrbit f x,
      Γ.u =ᶠ[𝓝[≠] (0:ℂ)] germ.u ∧ Γ.z =ᶠ[𝓝[≠] (0:ℂ)] germ.z := by
  -- Proposition 7.2, Steps 1–3. The resolved
  -- compact charts carry Lemma 6.4(i); uniqueness identifies the germ, and
  -- the finite fixed-u fiber excludes a constant multiplier.
  have hv (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
      torusVelocity f (u,z) = flowVelocity f (u,z) := torusVelocity_eq f u z hu hz
  have hreg : ∀ᶠ t in 𝓝[≠] (0:ℂ),
      germ.u t ≠ 0 ∧ germ.z t ≠ 0 ∧ AnalyticAt ℂ germ.u t ∧ AnalyticAt ℂ germ.z t ∧
      D f (germ.u t) (germ.z t) = (4*x:ℂ) ∧ HasDerivAt (fun s => (germ.u s,germ.z s))
        (torusVelocity f (germ.u t,germ.z t)) t := by
    filter_upwards [germ.regular] with t ht
    refine ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.1,?_⟩
    rw [hv _ _ ht.1 ht.2.1]
    exact ht.2.2.2.2.2.1.prodMk ht.2.2.2.2.2.2
  obtain ⟨a,ha,hau,haz,haD,hagu,hagz⟩ := extend_level_germ f x hx germ.u germ.z
    germ.u_meromorphic germ.z_meromorphic hreg
  let U := toMeromorphicNFOn (fun t => (torusCoord (a t).val).1) univ
  let Z := toMeromorphicNFOn (fun t => (torusCoord (a t).val).2) univ
  have hUn : MeromorphicNFOn U univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hZn : MeromorphicNFOn Z univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hU : ∀ s, U =ᶠ[𝓝[≠] s] (fun t => (torusCoord (a t).val).1) :=
    fun s => hau.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)
  have hZ : ∀ s, Z =ᶠ[𝓝[≠] s] (fun t => (torusCoord (a t).val).2) :=
    fun s => haz.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)
  have hUg : U =ᶠ[𝓝[≠] (0:ℂ)] germ.u := (hU 0).trans hagu
  have hZg : Z =ᶠ[𝓝[≠] (0:ℂ)] germ.z := (hZ 0).trans hagz
  have hUne : ¬ U =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => 0) := by
    intro he
    have hfalse : ∀ᶠ t in 𝓝[≠] (0:ℂ), False := by
      filter_upwards [germ.regular,hUg,he] with t ht hg he
      exact ht.1 (hg.symm.trans he)
    exact (Filter.Eventually.exists hfalse).choose_spec
  have hZne : ¬ Z =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => 0) := by
    intro he
    have hfalse : ∀ᶠ t in 𝓝[≠] (0:ℂ), False := by
      filter_upwards [germ.regular,hZg,he] with t ht hg he
      exact ht.2.1 (hg.symm.trans he)
    exact (Filter.Eventually.exists hfalse).choose_spec
  have hxne : x ≠ 0 := abs_pos.mp hx.1
  have hcn : (4*x:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hxne)
  have hUneI : ¬ U =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => -Complex.I) := by
    intro he
    have hfalse : ∀ᶠ t in 𝓝[≠] (0:ℂ), False := by
      filter_upwards [germ.regular,hUg,he] with t ht hg he
      have hgu : germ.u t = -Complex.I := hg.symm.trans he
      have hr : r (germ.u t) = 0 := by rw [hgu]; simp [r]
      exact hcn (ht.2.2.2.2.1.symm.trans (zero_r_trace f _ _ hr))
    exact (Filter.Eventually.exists hfalse).choose_spec
  have hdense (s : ℂ) : ∀ᶠ t in 𝓝[≠] s,
      U t ≠ 0 ∧ Z t ≠ 0 ∧ U t ≠ -Complex.I ∧ AnalyticAt ℂ U t ∧ AnalyticAt ℂ Z t := by
    filter_upwards [meromorphic_global_eventually_ne U hUn.meromorphicOn 0 hUne s,
      meromorphic_global_eventually_ne Z hZn.meromorphicOn 0 hZne s,
      meromorphic_global_eventually_ne U hUn.meromorphicOn (-Complex.I) hUneI s,
      (hUn.meromorphicOn s (mem_univ s)).eventually_analyticAt,
      (hZn.meromorphicOn s (mem_univ s)).eventually_analyticAt] with t hu hz hi hau haz
    exact ⟨hu,hz,hi,hau,haz⟩
  let W := toMeromorphicNFOn (fun t => (U t-Complex.I)/(U t+Complex.I)) univ
  have hW : ∀ s, AnalyticAt ℂ U s → U s ≠ -Complex.I → W s = layerMultiplier (U s) := by
    intro s hs hne
    exact normalized_quotient_value U hUn.meromorphicOn s hs hne
  have hnon : ¬ ∃ c, ∀ t, W t = c := by
    apply moving_germ_multiplier_nonconstant f x hxne germ W
    filter_upwards [hdense 0,hUg] with t ht hg
    exact ⟨by rw [← hg]; exact ht.2.2.1,by rw [hW t ht.2.2.2.1 ht.2.2.1,hg]⟩
  let Γ : CompleteLevelOrbit f x :=
    { u := U
      z := Z
      w := W
      u_meromorphic := hUn
      z_meromorphic := hZn
      w_meromorphic := meromorphicNFOn_toMeromorphicNFOn _ _
      torus_dense := hdense
      equation := by
        intro t hu hz hau haz
        obtain ⟨hlevel,hd⟩ := normalized_level_equation f x a ha haD U Z hU hZ t hu hz hau haz
        rw [hv _ _ hu hz] at hd
        have hdu : HasDerivAt U (flowVelocity f (U t,Z t)).1 t :=
          (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd
        have hdz : HasDerivAt Z (flowVelocity f (U t,Z t)).2 t :=
          (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd
        exact ⟨hlevel,hdu,hdz⟩
      multiplier := hW
      nonconstant := hnon }
  exact ⟨Γ,hUg,hZg⟩

/-- The paragraph after Proposition 7.2: at q=1 and x=0 there is a moving
local orbit with u=i and constant multiplier w=0. Thus the nonzero-level
restriction in the nonconstancy conclusion is essential. -/
theorem zero_level_moving_orbit (f : Flux) (hf : f.q = 1) :
    (∀ z : ℂ, z ≠ 0 → D f Complex.I z = 0 ∧
      flowVelocity f (Complex.I,z) = (0,(1+z^2)/2)) ∧
    ∃ z : ℂ → ℂ, z 0 = 1 ∧ AnalyticAt ℂ z 0 ∧ HasDerivAt z 1 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), z t ≠ 0 ∧ D f Complex.I (z t) = 0 ∧
        HasDerivAt (fun _ : ℂ => Complex.I) (flowVelocity f (Complex.I,z t)).1 t ∧
        HasDerivAt z (flowVelocity f (Complex.I,z t)).2 t ∧
        layerMultiplier Complex.I = 0) ∧
      ¬ ∃ c : ℂ, z =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => c) := by
  -- Direct substitution in (7.1), followed by its local solution through z=1.
  have hsub := PoissonSteps.zero_level_substitution f hf
  refine ⟨fun z hz => ⟨(hsub z hz).1,(hsub z hz).2.2⟩,?_⟩
  obtain ⟨z,hz0,hza,hzd,hze,hmoving⟩ := PoissonSteps.zero_level_local_solution
  refine ⟨z,hz0,hza,hzd,?_,hmoving⟩
  filter_upwards [hze] with t ht
  have hs := hsub (z t) ht.1
  refine ⟨ht.1,hs.1,?_,?_,hs.2.1⟩
  · rw [show flowVelocity f (Complex.I,z t) = (0,(1+z t^2)/2) from hs.2.2]
    exact hasDerivAt_const t Complex.I
  · rw [show flowVelocity f (Complex.I,z t) = (0,(1+z t^2)/2) from hs.2.2]
    exact ht.2

def physicalReflection (p : Pair) : Pair := (conj p.1,(conj p.2)⁻¹)
def complexReflection (f : Flux) (p : Pair) : Pair :=
  if Odd f.q then ((conj p.1)⁻¹,zOdd f^2*conj p.2)
  else (-conj p.1,(conj p.2)⁻¹)

/-- §7, the two antiholomorphic reflections and parity identities. -/
theorem reflection_identities (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    D f (-u) z = (-1:ℂ)^f.q*D f u z ∧
    D f u (-z) = (-1:ℂ)^f.q*D f u z ∧
    D f (physicalReflection (u,z)).1 (physicalReflection (u,z)).2 = conj (D f u z) ∧
    D f (complexReflection f (u,z)).1 (complexReflection f (u,z)).2 = conj (D f u z) ∧
    complexReflection f (complexReflection f (u,z)) = (u,z) := by
  -- §7, following Proposition 7.2: cleared-row parity and physical reality.
  have hreal : D f (conj u) (conj z)⁻¹ = conj (D f u z) := by
    simpa only [Complex.star_def] using (prop6a_trace_reality_symmetry f u z).symm
  refine ⟨ProveFlow.trace_neg_u f u z, ProveFlow.trace_neg_z f u z, hreal, ?_, ?_⟩
  · by_cases hq : Odd f.q
    · -- Odd q: compose physical reflection, reciprocity, and z ↦ -z.
      have hrec : D f (conj u)⁻¹ (reciprocityPhase f * conj z) =
          -conj (D f u z) := by
        simpa only [div_eq_mul_inv, inv_inv, hreal] using
          (prop7_reciprocity f (conj u) (conj z)⁻¹
            (by simpa using hu) (by simpa using hz)).1
      simp only [complexReflection, hq, ↓reduceIte]
      rw [ProveFlow.odd_phase_square f hq, neg_mul, ProveFlow.trace_neg_z,
        hq.neg_one_pow, hrec]
      ring
    · -- Even q: compose physical reflection and u ↦ -u.
      simp only [complexReflection, hq, ↓reduceIte]
      rw [ProveFlow.trace_neg_u, (Nat.not_odd_iff_even.mp hq).neg_one_pow, one_mul, hreal]
  · -- The phases have unit norm, so applying either reflection twice is identity.
    by_cases hq : Odd f.q
    · have hn : zOdd f ≠ 0 := zpow_ne_zero _ (omega_ne_zero f)
      have hc : conj (zOdd f) = (zOdd f)⁻¹ := by
        simpa only [Complex.star_def] using
          RowProofs.star_eq_inv_of_norm_one _ (ProveFlow.odd_phase_norm f)
      simp [complexReflection, hq, map_mul, map_pow, hc, inv_pow, hn]
    · simp [complexReflection, hq]

/-- A regular fixed solution germ includes the one-channel charts by meromorphic
continuation; invariance is equality of germs, not a totalised value at a pole. -/
def FixedGerm {f : Flux} {x : ℝ} (g : LevelGerm f x) : Prop :=
  ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ ‖w 0‖ < 1 ∧
    (∀ᶠ t in 𝓝[≠] (0:ℂ), w t = layerMultiplier (g.u t)) ∧
    (∀ᶠ t in 𝓝[≠] (0:ℂ),
      (g.u (conj t),g.z (conj t)) = complexReflection f (g.u t,g.z t))

/-- A real period of the resolved orbit, using equality of coordinate germs at
poles as well as equality at affine regular points. -/
def OrbitPeriod {f : Flux} {x : ℝ} (Γ : CompleteLevelOrbit f x) (T : ℝ) : Prop :=
  ∀ s : ℂ, (fun t => (Γ.u (t+T),Γ.z (t+T))) =ᶠ[𝓝[≠] s]
    (fun t => (Γ.u t,Γ.z t))

/-- Lemma 6.4(ii), real return times on either one-site physical oval. -/
theorem one_site_real_periods (f : Flux) (hf : f.q = 1) (x : ℝ)
    (hx : 0 < |x| ∧ |x| < 1) (Γ : CompleteLevelOrbit f x)
    (hw : AnalyticAt ℂ Γ.w 0) (hphys : ‖Γ.w 0‖ = 1)
    (T : ℝ) :
    ((fun t => (Γ.u (t+T),Γ.z (t+T))) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun t => (Γ.u t,Γ.z t))) ↔ ∃ n : ℤ, T = n*(4*K x) := by
  -- Lemma 6.4(ii), last sentence, using the physical real-oval elapsed-time
  -- calculation in Example 3.3. The multiplier chart includes u=0 and ∞;
  -- equality is recovered as equality of coordinate germs at both stops.
  have hdata : ProveFlow.OneSiteTorusData x Γ.u Γ.z Γ.w := by
    refine ⟨Γ.torus_dense,?_,Γ.multiplier⟩
    intro t hut hzt haut hazt
    obtain ⟨hlevel,hdu,hdz⟩ := Γ.equation t hut hzt haut hazt
    rw [StopProofs.one_site_D f hf] at hlevel
    have hvu : (flowVelocity f (Γ.u t,Γ.z t)).1 =
        Complex.I/4*((Γ.u t)^2+1)*(Γ.z t-(Γ.z t)⁻¹) := by
      simp only [flowVelocity,hf,Nat.cast_one,mul_one,
        ProveFlow.one_site_Dz f hf (Γ.u t) (Γ.z t) hzt]
      simp only [r]
      field_simp [hut,hzt]
    have hvz : (flowVelocity f (Γ.u t,Γ.z t)).2 =
        -Complex.I/4*(Γ.u t-(Γ.u t)⁻¹)*((Γ.z t)^2+1) := by
      simp only [flowVelocity,hf,Nat.cast_one,mul_one,
        ProveFlow.one_site_Du f hf (Γ.u t) (Γ.z t) hut]
      field_simp [hut,hzt]
    exact ⟨hlevel,by simpa only [hvu] using hdu,by simpa only [hvz] using hdz⟩
  exact ProveFlow.one_site_periods_from_torus_data x hx Γ.u Γ.z Γ.w hdata
    Γ.w_meromorphic Γ.z_meromorphic hw hphys T

/-- Proposition 7.1, ranks on the full 2q branches (the cyclic convention
chooses the first phase on each open half-turn). -/
def rankMonodromy (f : Flux) (m : Fin (2*f.q)) : Fin (2*f.q) :=
  ⟨(m.val+2*f.p)%(2*f.q), Nat.mod_lt _ (Nat.mul_pos (by decide) f.q_pos)⟩


end Preprint
end HarperSquare





