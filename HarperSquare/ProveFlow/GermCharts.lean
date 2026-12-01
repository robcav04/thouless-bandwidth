import HarperSquare.ProveFlow.TopologicalCharts
import HarperSquare.ProveFlow.GermAtlas
import HarperSquare.ProveFlow.ComplexStability
import HarperSquare.ProveFlow.ComplexPreservation

/-! The ambient-chart proof of Lemma 6.4(i), allowing local solution germs
as input. This is the same shrinking, overlap, and small-parallelogram proof
used by `global_complex_flow`; a global choice of each local map is unnecessary. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace HarperSquare.ProveFlow

structure GermChart (X : Type*) [TopologicalSpace X] where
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
      (field (coord (localFlow t p))) t) ∧ True

section
variable {X : Type*} [TopologicalSpace X]

theorem germ_chart_coord_continuous (C : GermChart X) : ContinuousOn C.coord C.source :=
  continuousOn_iff_continuous_domRestrict.mpr C.embedding.continuous

def germ_chart_inverse (C : GermChart X) (p₀ : X) (y : Fin C.dim → ℂ) : X := by
  classical
  exact if hy : y ∈ range (fun p : C.source => C.coord p) then
    (C.embedding.toHomeomorph.symm ⟨y,hy⟩).val else p₀

theorem germ_chart_inverse_source (C : GermChart X) (p₀ : X) (y : Fin C.dim → ℂ)
    (hy : y ∈ range (fun p : C.source => C.coord p)) : germ_chart_inverse C p₀ y ∈ C.source := by
  simp only [germ_chart_inverse,dite_eq_left hy]
  exact (C.embedding.toHomeomorph.symm ⟨y,hy⟩).property

theorem germ_chart_inverse_coord (C : GermChart X) (p₀ : X) (y : Fin C.dim → ℂ)
    (hy : y ∈ range (fun p : C.source => C.coord p)) : C.coord (germ_chart_inverse C p₀ y) = y := by
  simp only [germ_chart_inverse,dite_eq_left hy]
  exact congrArg Subtype.val (C.embedding.toHomeomorph.apply_symm_apply ⟨y,hy⟩)

theorem germ_chart_coord_inverse (C : GermChart X) (p₀ p : X) (hp : p ∈ C.source) :
    germ_chart_inverse C p₀ (C.coord p) = p := by
  have hmem : C.coord p ∈ range (fun q : C.source => C.coord q) := ⟨⟨p,hp⟩,rfl⟩
  simp only [germ_chart_inverse,dite_eq_left hmem]
  exact congrArg Subtype.val (C.embedding.toHomeomorph.symm_apply_apply ⟨p,hp⟩)

theorem germ_chart_inverse_continuous (C : GermChart X) (p₀ : X) :
    ContinuousOn (germ_chart_inverse C p₀) (range (fun p : C.source => C.coord p)) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun y : range (fun p : C.source => C.coord p) => germ_chart_inverse C p₀ y)
  have he : (fun y : range (fun p : C.source => C.coord p) => germ_chart_inverse C p₀ y) =
      (fun y => (C.embedding.toHomeomorph.symm y).val) := by
    funext y
    simp only [germ_chart_inverse,dite_eq_left y.property]
  rw [he]
  exact continuous_subtype_val.comp C.embedding.toHomeomorph.symm.continuous

/-- Ambient ODE uniqueness identifies a coordinate solution with the given
local flow germ at every time (Lemma 6.4(i), overlap step). -/
theorem germ_chart_solution_germ (C : GermChart X) (f : ℂ → X) (S : Set ℂ) (hS : IsOpen S)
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

open Set Filter Metric
open scoped Topology NNReal
variable {X : Type*} [TopologicalSpace X]

/-- A uniformly defined ambient disk becomes a flow patch on the embedded
level set, by relative closedness and uniqueness (Lemma 6.4(i)). -/
theorem germ_chart_germ_patch_of_ball (n : ℕ) (charts : Fin n → GermChart X)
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
  have hPo : IsOpen P := (germ_chart_coord_continuous C).isOpen_inter_preimage C.source_open isOpen_ball
  have hpc (p : X) (hp : p ∈ P) : C.coord p ∈ closedBall (C.coord p₀) (r/2) :=
    ball_subset_closedBall hp.2
  have hpres (p : X) (hp : p ∈ P) : ∀ t ∈ ball (0:ℂ) R, α (C.coord p) t ∈ Y := by
    have hd := hα (C.coord p) (hpc p hp)
    apply complex_disk_preserves_locally_closed R hR C.field Y O hclosed hlocal _ hd.2.1
      (fun t ht => hV _ (hd.2.2.2 t ht)) (fun t ht => (hball (hd.2.2.2 t ht)).1)
    rw [hd.1]
    exact ⟨⟨p,hp.1⟩,rfl⟩
  let F : ℂ → X → X := fun t p => germ_chart_inverse C p₀ (α (C.coord p) t)
  have hsource (p : X) (hp : p ∈ P) (t : ℂ) (ht : t ∈ ball (0:ℂ) R) :
      F t p ∈ C.source := germ_chart_inverse_source C p₀ _ (hpres p hp t ht)
  have hcoord (p : X) (hp : p ∈ P) (t : ℂ) (ht : t ∈ ball (0:ℂ) R) :
      C.coord (F t p) = α (C.coord p) t := germ_chart_inverse_coord C p₀ _ (hpres p hp t ht)
  have hzero (p : X) (hp : p ∈ P) : F 0 p = p := by
    dsimp only [F]
    rw [(hα (C.coord p) (hpc p hp)).1,germ_chart_coord_inverse C p₀ p hp.1]
  have hcont : ContinuousOn (fun a : ℂ × X => F a.1 a.2) (ball 0 R ×ˢ P) := by
    have hinner : ContinuousOn (fun a : ℂ × X => (C.coord a.2,a.1)) (ball 0 R ×ˢ P) :=
      ((germ_chart_coord_continuous C).comp continuous_snd.continuousOn (fun a ha => ha.2.1)).prodMk
        continuous_fst.continuousOn
    have hac := hαc.comp hinner (fun a ha => ⟨hpc a.2 ha.2,ha.1⟩)
    exact (germ_chart_inverse_continuous C p₀).comp hac (fun a ha => hpres a.2 ha.2 a.1 ha.1)
  have hderiv (p : X) (hp : p ∈ P) (t : ℂ) (ht : t ∈ ball (0:ℂ) R) :
      HasDerivAt (fun z => C.coord (F z p)) (C.field (C.coord (F t p))) t := by
    rw [hcoord p hp t ht]
    apply ((hα (C.coord p) (hpc p hp)).2.1 t ht).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds ht] with z hz
    exact hcoord p hp z hz
  refine ⟨⟨P,hPo,R,hR,F,hzero,hcont,?_⟩,?_⟩
  · intro p hp t ht
    exact ⟨j,hsource p hp t ht,germ_chart_solution_germ C (fun t => F t p) (ball 0 R)
      isOpen_ball (hsource p hp) (hderiv p hp) t ht⟩
  · exact ⟨hp₀,mem_ball_self (by linarith)⟩


end

section

open Set Filter Metric
open scoped Topology NNReal
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Shrinking an embedded chart supplies a uniform local time disk around
each initial state; compactness will make the time radius uniform globally.
This is the first sentence of the proof of Lemma 6.4(i). -/
theorem germ_chart_germ_patch_exists (n : ℕ) (charts : Fin n → GermChart X)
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
  exact germ_chart_germ_patch_of_ball n charts j p₀ hp₀ O hclosed r R M K hr hR hM hRM hRK
    (fun y hy => (hsub hy).1) hLr hB


end

section

open Set Filter
open scoped Topology


theorem global_uniform_flow_from_germ_charts {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (n : ℕ) (charts : Fin n → GermChart X)
    (hcover : ∀ p, ∃ j, p ∈ (charts j).source)
    (hagree : ∀ i j p, p ∈ (charts i).source → p ∈ (charts j).source →
      (fun t => (charts i).localFlow t p) =ᶠ[𝓝 (0:ℂ)]
        (fun t => (charts j).localFlow t p)) :
    ∃ G : UniformLocalComplexFlow X, ∀ j p, p ∈ (charts j).source →
      (fun t => G.globalAct t p) =ᶠ[𝓝 (0:ℂ)] (fun t => (charts j).localFlow t p) := by
  classical
  have hex (p : X) :
      ∃ F : GermFlowPatch (fun i => (charts i).source) (fun i => (charts i).localFlow),
        p ∈ F.initial := by
    obtain ⟨j,hj⟩ := hcover p
    exact germ_chart_germ_patch_exists n charts j p hj
  choose F hF using hex
  obtain ⟨G,hG⟩ := uniform_local_flow_from_germ_patches
    (fun i => (charts i).source) (fun i => (charts i).localFlow) hagree F
    (fun p => ⟨p,hF p⟩)
  exact ⟨G,fun j p hp => (G.global_germ p).trans (hG p j hp)⟩

end
end HarperSquare.ProveFlow
