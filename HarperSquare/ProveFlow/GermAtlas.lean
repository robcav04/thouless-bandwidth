import HarperSquare.ProveFlow.Subdivision
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact

noncomputable section
open Set Filter Metric
open scoped Topology
namespace HarperSquare.ProveFlow

variable {X J : Type*} [TopologicalSpace X]

def FollowsGerms (U : J → Set X) (A : J → ℂ → X → X)
    (f : ℂ → X) (S : Set ℂ) : Prop :=
  ∀ t ∈ S, ∃ j, f t ∈ U j ∧
    (fun h => f (t+h)) =ᶠ[𝓝 (0:ℂ)] (fun h => A j h (f t))

theorem followsGerms_any (U : J → Set X) (A : J → ℂ → X → X)
    (hag : ∀ i j p, p ∈ U i → p ∈ U j →
      (fun t => A i t p) =ᶠ[𝓝 (0:ℂ)] (fun t => A j t p))
    (f : ℂ → X) (S : Set ℂ) (hf : FollowsGerms U A f S)
    (t : ℂ) (ht : t ∈ S) (j : J) (hj : f t ∈ U j) :
    (fun h => f (t+h)) =ᶠ[𝓝 (0:ℂ)] (fun h => A j h (f t)) := by
  obtain ⟨i,hi,he⟩ := hf t ht
  exact he.trans (hag i j (f t) hi hj)

/-- Uniqueness while following the compatible local flow germs: the equality
set is open by uniqueness on an overlap and closed by Hausdorffness. This is
the overlap step in the small-parallelogram construction of Lemma 6.4(i). -/
theorem germ_solutions_eqOn [T2Space X]
    (U : J → Set X) (A : J → ℂ → X → X)
    (hag : ∀ i j p, p ∈ U i → p ∈ U j →
      (fun t => A i t p) =ᶠ[𝓝 (0:ℂ)] (fun t => A j t p))
    (f g : ℂ → X) (S : Set ℂ) (hS : IsPreconnected S)
    (hf : FollowsGerms U A f S) (hg : FollowsGerms U A g S)
    (hfc : ContinuousOn f S) (hgc : ContinuousOn g S)
    (s : ℂ) (hs : s ∈ S) (heq : f s = g s) : EqOn f g S := by
  let T : Set S := {t | f t = g t}
  have hclosed : IsClosed T := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp hfc)
    (continuousOn_iff_continuous_domRestrict.mp hgc)
  have hopen : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨j,hj,hfj⟩ := hf t t.property
    have hgj := followsGerms_any U A hag g S hg t t.property j (ht ▸ hj)
    have he : (fun h => f ((t:ℂ)+h)) =ᶠ[𝓝 (0:ℂ)] (fun h => g ((t:ℂ)+h)) := by
      rw [← ht] at hgj
      exact hfj.trans hgj.symm
    have hc : Tendsto (fun z : S => (z:ℂ)-(t:ℂ)) (𝓝 t) (𝓝 (0:ℂ)) := by
      simpa only [sub_self] using
        (show Continuous (fun z : S => (z:ℂ)-(t:ℂ)) from
          continuous_subtype_val.sub continuous_const).continuousAt.tendsto (x := t)
    filter_upwards [he.comp_tendsto hc] with z hz
    simpa [T,add_sub_cancel_left] using hz
  letI : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hall : T = univ := (show IsClopen T from ⟨hclosed,hopen⟩).eq_univ ⟨⟨s,hs⟩,heq⟩
  intro t ht
  exact show (⟨t,ht⟩ : S) ∈ T from hall ▸ mem_univ _

theorem followsGerms_translate (U : J → Set X) (A : J → ℂ → X → X)
    (f : ℂ → X) (S : Set ℂ) (hf : FollowsGerms U A f S) (s : ℂ) :
    FollowsGerms U A (fun t => f (t+s)) {t | t+s ∈ S} := by
  intro t ht
  obtain ⟨j,hj,he⟩ := hf (t+s) ht
  refine ⟨j,hj,?_⟩
  filter_upwards [he] with h hh
  convert hh using 1 <;> congr 1 <;> ring

structure GermFlowPatch (U : J → Set X) (A : J → ℂ → X → X) where
  initial : Set X
  initial_open : IsOpen initial
  radius : ℝ
  positive : 0 < radius
  flow : ℂ → X → X
  zero : ∀ p ∈ initial, flow 0 p = p
  continuous : ContinuousOn (fun a : ℂ × X => flow a.1 a.2) (ball 0 radius ×ˢ initial)
  germs : ∀ p ∈ initial, FollowsGerms U A (fun t => flow t p) (ball 0 radius)

theorem germFlowPatch_agree [T2Space X]
    (U : J → Set X) (A : J → ℂ → X → X)
    (hag : ∀ i j p, p ∈ U i → p ∈ U j →
      (fun t => A i t p) =ᶠ[𝓝 (0:ℂ)] (fun t => A j t p))
    (F G : GermFlowPatch U A) (p : X) (hp : p ∈ F.initial) (hq : p ∈ G.initial)
    (t : ℂ) (ht : ‖t‖ < F.radius) (hu : ‖t‖ < G.radius) : F.flow t p = G.flow t p := by
  let R := min F.radius G.radius
  have hR : 0 < R := lt_min F.positive G.positive
  have hsubF : ball (0:ℂ) R ⊆ ball 0 F.radius := ball_subset_ball (min_le_left _ _)
  have hsubG : ball (0:ℂ) R ⊆ ball 0 G.radius := ball_subset_ball (min_le_right _ _)
  have hcF : ContinuousOn (fun t => F.flow t p) (ball 0 R) :=
    F.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t h => ⟨hsubF h,hp⟩)
  have hcG : ContinuousOn (fun t => G.flow t p) (ball 0 R) :=
    G.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t h => ⟨hsubG h,hq⟩)
  exact germ_solutions_eqOn U A hag _ _ _ (convex_ball (0:ℂ) R).isPreconnected
    (fun s hs => F.germs p hp s (hsubF hs))
    (fun s hs => G.germs p hq s (hsubG hs)) hcF hcG 0 (mem_ball_self hR)
    ((F.zero p hp).trans (G.zero p hq).symm) (by simpa [R] using lt_min ht hu)




variable {I : Type*}

def germPatchDomain (U : J → Set X) (A : J → ℂ → X → X) (F : I → GermFlowPatch U A) :
    Set (ℂ × X) := ⋃ i, ball 0 (F i).radius ×ˢ (F i).initial

def patchedGermFlow (U : J → Set X) (A : J → ℂ → X → X) (F : I → GermFlowPatch U A)
    (t : ℂ) (p : X) : X := by
  classical
  exact
  if h : ∃ i, t ∈ ball (0:ℂ) (F i).radius ∧ p ∈ (F i).initial
  then (F h.choose).flow t p else p

theorem patchedGermFlow_eq [T2Space X]
    (U : J → Set X) (A : J → ℂ → X → X)
    (hag : ∀ i j p, p ∈ U i → p ∈ U j →
      (fun t => A i t p) =ᶠ[𝓝 (0:ℂ)] (fun t => A j t p))
    (F : I → GermFlowPatch U A) (i : I) (p : X) (hp : p ∈ (F i).initial)
    (t : ℂ) (ht : t ∈ ball (0:ℂ) (F i).radius) :
    patchedGermFlow U A F t p = (F i).flow t p := by
  let h : ∃ i, t ∈ ball (0:ℂ) (F i).radius ∧ p ∈ (F i).initial := ⟨i,ht,hp⟩
  rw [patchedGermFlow,dite_eq_left h]
  exact germFlowPatch_agree U A hag _ _ p h.choose_spec.2 hp t
    (by simpa using h.choose_spec.1) (by simpa using ht)

theorem germPatchDomain_open (U : J → Set X) (A : J → ℂ → X → X)
    (F : I → GermFlowPatch U A) : IsOpen (germPatchDomain U A F) :=
  isOpen_iUnion fun i => isOpen_ball.prod (F i).initial_open

theorem patchedGermFlow_continuous [T2Space X]
    (U : J → Set X) (A : J → ℂ → X → X)
    (hag : ∀ i j p, p ∈ U i → p ∈ U j →
      (fun t => A i t p) =ᶠ[𝓝 (0:ℂ)] (fun t => A j t p))
    (F : I → GermFlowPatch U A) :
    ContinuousOn (fun a : ℂ × X => patchedGermFlow U A F a.1 a.2) (germPatchDomain U A F) := by
  intro a ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  have hc := (F i).continuous.continuousAt ((isOpen_ball.prod (F i).initial_open).mem_nhds hi)
  apply ContinuousAt.continuousWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [(isOpen_ball.prod (F i).initial_open).mem_nhds hi] with b hb
  exact patchedGermFlow_eq U A hag F i b.2 hb.2 b.1 hb.1

theorem patchedGermFlow_germs [T2Space X]
    (U : J → Set X) (A : J → ℂ → X → X)
    (hag : ∀ i j p, p ∈ U i → p ∈ U j →
      (fun t => A i t p) =ᶠ[𝓝 (0:ℂ)] (fun t => A j t p))
    (F : I → GermFlowPatch U A) (p : X) :
    FollowsGerms U A (fun t => patchedGermFlow U A F t p)
      {t | (t,p) ∈ germPatchDomain U A F} := by
  intro t ht
  obtain ⟨i,hti,hpi⟩ := mem_iUnion.mp ht
  obtain ⟨j,hj,hgj⟩ := (F i).germs p hpi t hti
  have he := patchedGermFlow_eq U A hag F i p hpi t hti
  refine ⟨j,?_,?_⟩
  · change patchedGermFlow U A F t p ∈ U j
    rw [he]
    exact hj
  have hnear : ∀ᶠ h : ℂ in 𝓝 (0:ℂ), t+h ∈ ball (0:ℂ) (F i).radius := by
    have hc : Tendsto (fun h : ℂ => t+h) (𝓝 (0:ℂ)) (𝓝 t) := by
      simpa only [add_zero] using
        (show Continuous (fun h : ℂ => t+h) from continuous_const.add continuous_id).continuousAt.tendsto (x := (0:ℂ))
    exact hc.eventually (isOpen_ball.mem_nhds hti)
  filter_upwards [hgj,hnear] with h hh hn
  rw [patchedGermFlow_eq U A hag F i p hpi (t+h) hn,he]
  exact hh

/-- Compactness supplies the single time disk after the local chart flows
have been glued on their open domains (Lemma 6.4(i), first sentence). -/
theorem uniform_germ_disk [CompactSpace X] [T2Space X]
    (U : J → Set X) (A : J → ℂ → X → X)
    (hag : ∀ i j p, p ∈ U i → p ∈ U j →
      (fun t => A i t p) =ᶠ[𝓝 (0:ℂ)] (fun t => A j t p))
    (F : I → GermFlowPatch U A) (hcover : ∀ p, ∃ i, p ∈ (F i).initial) :
    ∃ R : ℝ, 0 < R ∧
      ContinuousOn (fun a : ℂ × X => patchedGermFlow U A F a.1 a.2) {a | ‖a.1‖ < R} ∧
      (∀ p, patchedGermFlow U A F 0 p = p) ∧
      (∀ p, FollowsGerms U A (fun t => patchedGermFlow U A F t p) (ball 0 R)) := by
  have hprod : ({0}:Set ℂ) ×ˢ (univ:Set X) ⊆ germPatchDomain U A F := by
    rintro ⟨t,p⟩ ⟨rfl,_⟩
    obtain ⟨i,hi⟩ := hcover p
    exact mem_iUnion.mpr ⟨i,mem_ball_self (F i).positive,hi⟩
  obtain ⟨V,W,hV,hW,h0,hX,hVW⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (germPatchDomain_open U A F) hprod
  obtain ⟨R,hR,hRV⟩ := Metric.isOpen_iff.mp hV 0 (h0 (mem_singleton 0))
  have hball (t : ℂ) (ht : ‖t‖ < R) (p : X) : (t,p) ∈ germPatchDomain U A F :=
    hVW ⟨hRV (by simpa using ht),hX (mem_univ p)⟩
  refine ⟨R,hR,(patchedGermFlow_continuous U A hag F).mono (fun a ha => hball a.1 ha a.2),?_,?_⟩
  · intro p
    obtain ⟨i,hi⟩ := hcover p
    rw [patchedGermFlow_eq U A hag F i p hi 0 (mem_ball_self (F i).positive)]
    exact (F i).zero p hi
  · intro p t ht
    exact patchedGermFlow_germs U A hag F p t (hball t (by simpa using ht) p)




/-- Local addition is the small-parallelogram uniqueness step of Lemma 6.4(i). -/
theorem uniform_germ_add [T2Space X]
    (U : J → Set X) (A : J → ℂ → X → X)
    (hag : ∀ i j p, p ∈ U i → p ∈ U j →
      (fun t => A i t p) =ᶠ[𝓝 (0:ℂ)] (fun t => A j t p))
    (R : ℝ) (hR : 0 < R) (F : ℂ → X → X) (hzero : ∀ p, F 0 p = p)
    (hcont : ContinuousOn (fun a : ℂ × X => F a.1 a.2) {a | ‖a.1‖ < R})
    (hgerms : ∀ p, FollowsGerms U A (fun t => F t p) (ball 0 R))
    (s t : ℂ) (hst : ‖s‖+‖t‖ < R) (p : X) : F (s+t) p = F s (F t p) := by
  let S : Set ℂ := ball 0 R ∩ ball (-t) R
  have hSmem (r : ℂ) : r ∈ S ↔ ‖r‖ < R ∧ ‖r+t‖ < R := by
    simp [S,mem_ball,dist_eq_norm,sub_neg_eq_add]
  have hS : IsPreconnected S := ((convex_ball (0:ℂ) R).inter (convex_ball (-t) R)).isPreconnected
  have ht : ‖t‖ < R := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg s)) hst
  have hS0 : (0:ℂ) ∈ S := (hSmem 0).mpr (by simpa using And.intro hR ht)
  have hSs : s ∈ S := (hSmem s).mpr
    ⟨lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg t)) hst,(norm_add_le s t).trans_lt hst⟩
  have hfc : ContinuousOn (fun r => F (r+t) p) S :=
    hcont.comp ((continuous_id.add continuous_const).prodMk continuous_const).continuousOn
      (fun r hr => (hSmem r).mp hr |>.2)
  have hgc : ContinuousOn (fun r => F r (F t p)) S :=
    hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => (hSmem r).mp hr |>.1)
  have hf : FollowsGerms U A (fun r => F (r+t) p) S := by
    intro r hr
    exact followsGerms_translate U A _ _ (hgerms p) t r
      (by simpa using ((hSmem r).mp hr).2)
  have hg : FollowsGerms U A (fun r => F r (F t p)) S := by
    intro r hr
    exact hgerms (F t p) r (by simpa using ((hSmem r).mp hr).1)
  exact germ_solutions_eqOn U A hag _ _ S hS hf hg hfc hgc 0 hS0
    (by simp only [zero_add,hzero]) hSs

/-- The open local charts now give precisely the uniform local action to
which straight-path subdivision and small parallelograms apply. -/
theorem uniform_local_flow_from_germ_patches [CompactSpace X] [T2Space X]
    (U : J → Set X) (A : J → ℂ → X → X)
    (hag : ∀ i j p, p ∈ U i → p ∈ U j →
      (fun t => A i t p) =ᶠ[𝓝 (0:ℂ)] (fun t => A j t p))
    (F : I → GermFlowPatch U A) (hcover : ∀ p, ∃ i, p ∈ (F i).initial) :
    ∃ G : UniformLocalComplexFlow X, ∀ p j, p ∈ U j →
      (fun t => G.act t p) =ᶠ[𝓝 (0:ℂ)] (fun t => A j t p) := by
  obtain ⟨R,hR,hcont,hzero,hgerms⟩ := uniform_germ_disk U A hag F hcover
  let G : UniformLocalComplexFlow X :=
    ⟨R,hR,patchedGermFlow U A F,hzero,uniform_germ_add U A hag R hR _ hzero hcont hgerms,hcont⟩
  refine ⟨G,?_⟩
  intro p j hj
  have he := followsGerms_any U A hag _ _ (hgerms p) 0 (mem_ball_self hR) j (by simpa [hzero] using hj)
  simpa only [zero_add,hzero,G] using he

end HarperSquare.ProveFlow


