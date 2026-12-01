import HarperSquare.ProveWalk.IntervalTimeChain
import HarperSquare.ProveWalk.FlowSubdivision
import HarperSquare.ProveWalk.NodeSubdivision

/-! Lemma 6.4(i) and Proposition 6.5, Step 3:
subdivide a fixed image path among valid local time charts, integrate
each piece, and concatenate by the global flow addition law. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

structure ScalarCurveChart {X : Type*} [TopologicalSpace X]
    (Φ : Preprint.GlobalComplexFlow X) (γ : ℝ → X) (rate : ℝ → ℂ) (a b : ℝ) where
  chart : Preprint.FlowChart X
  readout : X → ℂ
  dimension : chart.dim = 1
  coordinate : ∀ p (i : Fin chart.dim), chart.coord p i = readout p
  unit_field : ∀ v (i : Fin chart.dim), chart.field v i = 1
  flow_match : ∀ p ∈ chart.source, (fun t => Φ.act t p) =ᶠ[𝓝 (0:ℂ)] (fun t => chart.localFlow t p)
  derivative : ∀ s ∈ Ioo a b, γ s ∈ chart.source →
    HasDerivAt (fun t => readout (γ t)) (rate s) s

lemma finite_time_transport {X : Type*} [TopologicalSpace X] [T2Space X]
    (Φ : Preprint.GlobalComplexFlow X) (γ : ℝ → X) (rate : ℝ → ℂ)
    (a b : ℝ) (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hrate : ContinuousOn rate (Icc a b))
    (hcover : ∀ s ∈ Icc a b, ∃ D : ScalarCurveChart Φ γ rate a b, γ s ∈ D.chart.source) :
    Φ.act (∫ s in a..b, rate s) (γ a) = γ b := by
  classical
  choose D hD using (fun s : Icc a b => hcover s s.property)
  let U : Icc a b → Set (Icc a b) := fun c =>
    (fun s : Icc a b => γ s) ⁻¹' (D c).chart.source
  have hU : ∀ c, IsOpen (U c) := fun c => (D c).chart.source_open.preimage hγ.domRestrict
  have hcov : ∀ s, ∃ c, s ∈ U c := fun s => ⟨s,hD s⟩
  obtain ⟨n,t,c,ht0,htn,htmono,htab,hpieces⟩ := finite_interval_chart_subdivision hab U hU hcov
  change t (Fin.last n) = b at htn
  have hstep : ∀ i : Fin n,
      Φ.act (∫ s in t i.castSucc..t i.succ, rate s) (γ (t i.castSucc)) = γ (t i.succ) := by
    intro i
    let d := D (c i)
    have hsub : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b := fun _ hs =>
      ⟨(htab i.castSucc).1.trans hs.1,hs.2.trans (htab i.succ).2⟩
    have hin : ∀ s ∈ Icc (t i.castSucc) (t i.succ), γ s ∈ d.chart.source := by
      intro s hs
      obtain ⟨hsab,hsc⟩ := hpieces i s hs
      exact hsc
    apply scalar_time_interval_advance d.chart Φ d.flow_match d.readout d.dimension d.coordinate d.unit_field
      (t i.castSucc) (t i.succ) (htmono (by change i.val ≤ i.val+1; omega)) γ (hγ.mono hsub) hin rate (hrate.mono hsub)
    intro s hs
    exact d.derivative s
      ⟨lt_of_le_of_lt (htab i.castSucc).1 hs.1,lt_of_lt_of_le hs.2 (htab i.succ).2⟩
      (hin s ⟨hs.1.le,hs.2.le⟩)
  have hflow := flow_subdivision Φ n
    (fun i => ∫ s in t i.castSucc..t i.succ, rate s) (fun i => γ (t i)) hstep
  have hcont : ContinuousOn rate (Icc (t 0) (t (Fin.last n))) := by
    rw [ht0,htn]
    exact hrate
  have hsum := interval_time_chain rate n t htmono hcont
  change Φ.act (∑ i : Fin n, ∫ s in t i.castSucc..t i.succ, rate s) (γ (t 0)) = γ (t (Fin.last n)) at hflow
  rwa [hsum,ht0,htn] at hflow

end HarperSquare.ProveWalk

