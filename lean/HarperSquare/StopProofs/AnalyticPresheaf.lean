import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible

noncomputable section
open scoped Topology
open CategoryTheory TopologicalSpace Opposite Filter Set
namespace HarperSquare.StopProofs

abbrev BranchValue := ℂ × ℝ

structure BranchSection (P : ℝ → BranchValue → Prop) (U : Opens ℝ) where
  val : ℝ → BranchValue
  analytic : AnalyticOnNhd ℝ val (U : Set ℝ)
  admissible : ∀ x ∈ U, P x (val x)
  outside : ∀ x ∉ U, val x=0

@[ext] lemma BranchSection.ext {P : ℝ → BranchValue → Prop} {U : Opens ℝ}
    {s t : BranchSection P U} (h : ∀ x, s.val x=t.val x) : s=t := by
  cases s
  cases t
  congr
  exact funext h

def BranchSection.restrict {P : ℝ → BranchValue → Prop} {U V : Opens ℝ}
    (hVU : V≤U) (s : BranchSection P U) : BranchSection P V where
  val := (V : Set ℝ).indicator s.val
  analytic := by
    intro x hx
    apply (s.analytic x (hVU hx)).congr
    filter_upwards [V.isOpen.mem_nhds hx] with y hy
    simp only [Set.indicator_of_mem hy]
  admissible := by
    intro x hx
    simpa only [Set.indicator_of_mem hx] using s.admissible x (hVU hx)
  outside := by
    intro x hx
    exact Set.indicator_of_notMem hx s.val

lemma BranchSection.restrict_apply {P : ℝ → BranchValue → Prop} {U V : Opens ℝ}
    (hVU : V≤U) (s : BranchSection P U) (x : ℝ) (hx : x∈V) :
    (s.restrict hVU).val x=s.val x := Set.indicator_of_mem hx s.val

def branchPresheaf (P : ℝ → BranchValue → Prop) :
    TopCat.Presheaf (Type) (TopCat.of ℝ) where
  obj U := BranchSection P (unop U)
  map {U V} i := TypeCat.ofHom (fun s : BranchSection P (unop U) => s.restrict i.unop.le)
  map_id := by
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    apply BranchSection.ext
    intro x
    by_cases hx : x∈unop U
    · exact s.restrict_apply le_rfl x hx
    · simp [BranchSection.restrict,hx,s.outside x hx]
  map_comp := by
    intro U V W i j
    apply ConcreteCategory.hom_ext
    intro s
    apply BranchSection.ext
    intro x
    change (s.restrict (j.unop.le.trans i.unop.le)).val x=
      ((s.restrict i.unop.le).restrict j.unop.le).val x
    by_cases hx : x∈unop W
    · simp only [BranchSection.restrict,Set.indicator_of_mem hx,
        Set.indicator_of_mem (j.unop.le hx)]
    · simp only [BranchSection.restrict,Set.indicator_of_notMem hx]

lemma branch_germ_eventuallyEq (P : ℝ → BranchValue → Prop) {U V : Opens ℝ}
    (x : ℝ) (hxU : x∈U) (hxV : x∈V) (s : BranchSection P U) (t : BranchSection P V)
    (h : (branchPresheaf P).germ U x hxU s=(branchPresheaf P).germ V x hxV t) :
    s.val=ᶠ[𝓝 x] t.val := by
  obtain ⟨W,hxW,iU,iV,heq⟩ := (branchPresheaf P).germ_eq x hxU hxV s t h
  change s.restrict iU.le=t.restrict iV.le at heq
  filter_upwards [W.isOpen.mem_nhds hxW] with y hy
  have hval := congrArg (fun a : BranchSection P W => a.val y) heq
  simpa only [BranchSection.restrict_apply _ _ _ hy] using hval

lemma branch_germ_injective (P : ℝ → BranchValue → Prop) (U : Opens ℝ)
    (hU : _root_.IsPreconnected (U : Set ℝ)) (x : ℝ) (hx : x∈U) :
    Function.Injective ((branchPresheaf P).germ U x hx) := by
  intro s t hst
  have he := branch_germ_eventuallyEq P x hx hx s t hst
  have heq := s.analytic.eqOn_of_preconnected_of_eventuallyEq t.analytic hU hx he
  apply BranchSection.ext
  intro y
  by_cases hy : y∈U
  · exact heq hy
  · rw [s.outside y hy,t.outside y hy]

lemma branch_germ_eq_of_eventuallyEq (P : ℝ → BranchValue → Prop) {U V : Opens ℝ}
    (x : ℝ) (hxU : x∈U) (hxV : x∈V) (s : BranchSection P U) (t : BranchSection P V)
    (h : s.val=ᶠ[𝓝 x] t.val) :
    (branchPresheaf P).germ U x hxU s=(branchPresheaf P).germ V x hxV t := by
  obtain ⟨O,hOs,hOo,hxO⟩ := mem_nhds_iff.mp h
  let W : Opens ℝ := U ⊓ V ⊓ ⟨O,hOo⟩
  have hxW : x∈W := ⟨⟨hxU,hxV⟩,hxO⟩
  let iU : W ⟶ U := homOfLE (by intro y hy; exact hy.1.1)
  let iV : W ⟶ V := homOfLE (by intro y hy; exact hy.1.2)
  have hr : (branchPresheaf P).map iU.op s=(branchPresheaf P).map iV.op t := by
    change s.restrict iU.le=t.restrict iV.le
    apply BranchSection.ext
    intro y
    by_cases hy : y∈W
    · rw [BranchSection.restrict_apply _ _ _ hy,BranchSection.restrict_apply _ _ _ hy]
      exact hOs hy.2
    · simp [BranchSection.restrict,hy]
  rw [← (branchPresheaf P).germ_res_apply iU x hxW s,
    ← (branchPresheaf P).germ_res_apply iV x hxW t,hr]

lemma exists_branchValue (P : ℝ → BranchValue → Prop) (a : (branchPresheaf P).EtaleSpace) :
    ∃ v : BranchValue, ∀ (U : Opens ℝ) (hx : a.base∈U) (s : BranchSection P U),
      (branchPresheaf P).germ U a.base hx s=a.germ → v=s.val a.base := by
  obtain ⟨U,hx,s,hs⟩ := (branchPresheaf P).exists_germ_eq a.germ
  refine ⟨s.val a.base,?_⟩
  intro V hy t ht
  exact (branch_germ_eventuallyEq P a.base hx hy s t (hs.trans ht.symm)).self_of_nhds

def branchValue (P : ℝ → BranchValue → Prop) (a : (branchPresheaf P).EtaleSpace) : BranchValue :=
  Classical.choose (exists_branchValue P a)

lemma branchValue_eq (P : ℝ → BranchValue → Prop) (a : (branchPresheaf P).EtaleSpace)
    (U : Opens ℝ) (hx : a.base∈U) (s : BranchSection P U)
    (hs : (branchPresheaf P).germ U a.base hx s=a.germ) : branchValue P a=s.val a.base :=
  Classical.choose_spec (exists_branchValue P a) U hx s hs

lemma branch_extension (P : ℝ → BranchValue → Prop)
    (hlocal : ∀ x : ℝ, ∃ (U : Opens ℝ), x∈U ∧ _root_.IsPreconnected (U : Set ℝ) ∧
      ∀ y (hy : y∈U), Function.Surjective ((branchPresheaf P).germ U y hy))
    (x₀ : ℝ) (a₀ : ToType ((branchPresheaf P).stalk x₀)) :
    ∃ S : BranchSection P ⊤, (branchPresheaf P).germ ⊤ x₀ (by trivial) S=a₀ := by
  have hbij : ∀ x : ℝ, ∃ U : Opens ℝ, x∈U ∧
      ∀ y (hy : y∈U), Function.Bijective ((branchPresheaf P).germ U y hy) := by
    intro x
    obtain ⟨U,hx,hU,hs⟩ := hlocal x
    exact ⟨U,hx,fun y hy => ⟨branch_germ_injective P U hU y hy,hs y hy⟩⟩
  have hcov := TopCat.Presheaf.EtaleSpace.isCoveringMap_base (F := branchPresheaf P) hbij
  let A : (branchPresheaf P).EtaleSpace := ⟨x₀,a₀⟩
  obtain ⟨L,hL,hUnique⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id ℝ) x₀ A rfl
  have hbase (x : ℝ) : (L x).base=x := congr_fun hL.2 x
  let f : ℝ → BranchValue := fun x => branchValue P (L x)
  have hfa (x : ℝ) : AnalyticAt ℝ f x := by
    obtain ⟨U,hxU,s,hs⟩ := TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto
      L.continuous.continuousAt.tendsto
    have he : f=ᶠ[𝓝 x] s.val := by
      filter_upwards [hs] with y hy
      obtain ⟨hy,hg⟩ := hy
      calc
        f y=s.val (L y).base := branchValue_eq P (L y) U hy s hg.symm
        _=s.val y := congrArg s.val (hbase y)
    apply (s.analytic x (by simpa only [hbase] using! hxU)).congr he.symm
  have hadm (x : ℝ) : P x (f x) := by
    obtain ⟨U,hxU,s,hs⟩ := (branchPresheaf P).exists_germ_eq (L x).germ
    have he : f x=s.val (L x).base := branchValue_eq P (L x) U hxU s hs
    rw [he]
    simpa only [hbase] using s.admissible (L x).base hxU
  let S : BranchSection P ⊤ := ⟨f,(fun x _ => hfa x),(fun x _ => hadm x),
    (by intro x hx; simp at hx)⟩
  obtain ⟨U,hxU,s,hs⟩ := (branchPresheaf P).exists_germ_eq a₀
  have hA := A.eventually_nhds hxU s hs
  have hLT : Tendsto L (𝓝 x₀) (𝓝 A) := by
    simpa only [hL.1] using L.continuous.continuousAt.tendsto (x := x₀)
  have he : S.val=ᶠ[𝓝 x₀] s.val := by
    filter_upwards [hLT.eventually hA] with y hy
    obtain ⟨hy,hg⟩ := hy
    calc
      S.val y=s.val (L y).base := branchValue_eq P (L y) U hy s hg.symm
      _=s.val y := congrArg s.val (hbase y)
  exact ⟨S,(branch_germ_eq_of_eventuallyEq P x₀ (by trivial) hxU S s he).trans hs⟩

end HarperSquare.StopProofs
