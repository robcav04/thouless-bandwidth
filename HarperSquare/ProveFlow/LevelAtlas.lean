import HarperSquare.ProveFlow.ChannelLocal
import HarperSquare.ProveFlow.ChannelBoundary
import HarperSquare.ProveFlow.StopZeroLocal

/-! Proposition 7.2, Steps 1–3: every point of the compact graph closure lies
in the original torus chart, a resolved stopped chart, or one of the two
finite nonzero channel charts. -/
noncomputable section
open Set Filter
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

theorem channel_escape_source (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (c : Bool) (p : ResolvedLevel f x) (u₀ : ℂ) (hu₀ : u₀ ≠ 0)
    (hpu : p.val 0 = (u₀ : OnePoint ℂ))
    (hpz : p.val 1 = if c then ((0:ℂ) : OnePoint ℂ) else ∞) :
    p.val ∈ channelSource f c := by
  obtain ⟨a,ha⟩ := resolved_level_sequence f x p
  let u : ℕ → ℂ := fun n => (a n).val.1
  let z : ℕ → ℂ := fun n => (a n).val.2
  have hun (n : ℕ) : u n ≠ 0 := (a n).property.1
  have hzn (n : ℕ) : z n ≠ 0 := (a n).property.2.1
  have h0 := ((continuous_apply 0).tendsto p.val).comp ha
  change Tendsto (fun n => (u n : OnePoint ℂ)) atTop (𝓝 (p.val 0)) at h0
  rw [hpu] at h0
  have hu : Tendsto u atTop (𝓝 u₀) := sphere_limit_value u (u₀ : OnePoint ℂ) (OnePoint.coe_ne_infty _) h0
  have h1 := ((continuous_apply 1).tendsto p.val).comp ha
  change Tendsto (fun n => (z n : OnePoint ℂ)) atTop (𝓝 (p.val 1)) at h1
  have hs : Tendsto (fun n => if c then z n else (z n)⁻¹) atTop (𝓝 0) := by
    cases c
    · have hz : p.val 1 = ∞ := by simpa only [Bool.false_eq_true,ite_false] using hpz
      rw [hz] at h1
      have hi := (sphereInv_continuous.tendsto ∞).comp h1
      change Tendsto (fun n => sphereInv (z n : OnePoint ℂ)) atTop (𝓝 (sphereInv ∞)) at hi
      have heq : (fun n => sphereInv (z n : OnePoint ℂ)) =
          (fun n => (((z n)⁻¹:ℂ) : OnePoint ℂ)) := funext fun n => sphereInv_coe _ (hzn n)
      rw [heq,sphereInv_infty] at hi
      exact sphere_limit_value (fun n => (z n)⁻¹) ((0:ℂ) : OnePoint ℂ) (OnePoint.coe_ne_infty _) hi
    · have hz : p.val 1 = ((0:ℂ) : OnePoint ℂ) := by simpa only [ite_true] using hpz
      rw [hz] at h1
      exact sphere_limit_value z ((0:ℂ) : OnePoint ℂ) (OnePoint.coe_ne_infty _) h1
  obtain ⟨huI,v,hvn,φ,hφ,hv,hH⟩ := channel_boundary_limit_states f x hx u z u₀ hu₀ hu
    (fun n => (a n).property) c hs
  have hslot (n : ℕ) : levelState f (u n) (z n) (channelSlot c) =
      ((if c then r (u n)/z n else r (u n)*z n : ℂ) : OnePoint ℂ) := by cases c <;> rfl
  have hslotlim := ((continuous_apply (channelSlot c)).tendsto p.val).comp ha
  change Tendsto (fun n => levelState f (u n) (z n) (channelSlot c)) atTop (𝓝 (p.val (channelSlot c))) at hslotlim
  simp_rw [hslot] at hslotlim
  have hφslot : Tendsto (fun n => ((if c then r (u (φ n))/z (φ n) else r (u (φ n))*z (φ n) : ℂ) : OnePoint ℂ))
      atTop (𝓝 (p.val (channelSlot c))) := by
    simpa only [Function.comp_def] using hslotlim.comp hφ.tendsto_atTop
  have hpslot : p.val (channelSlot c) = (v : OnePoint ℂ) := tendsto_nhds_unique hφslot
    (OnePoint.isOpenEmbedding_coe.continuous.continuousAt.tendsto.comp hv)
  have hr : r u₀ = 0 := by rcases huI with rfl | rfl <;> norm_num [r,Complex.inv_I]
  change p.val 0 ≠ ∞ ∧ p.val (channelSlot c) ≠ ∞ ∧
    (sphereValue (p.val 0),sphereValue (p.val (channelSlot c))) ∈ channelAmbient f c
  rw [hpu,hpslot]
  simp only [sphereValue_coe]
  exact ⟨OnePoint.coe_ne_infty _,OnePoint.coe_ne_infty _,channelAmbient_boundary f c u₀ v hu₀ hvn hr⟩

def levelCharts (f : Flux) (x : ℝ) (hx : |x| < 1) : Fin 5 → GermChart (ResolvedLevel f x) :=
  ![torusGermChart f x,stopInfinityGermChart f x hx,stopZeroGermChart f x hx,
    channelGermChart f x true,channelGermChart f x false]

theorem levelCharts_cover (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    ∀ p : ResolvedLevel f x, ∃ j : Fin 5, p ∈ (levelCharts f x hx.2 j).source := by
  intro p
  by_cases h0 : p.val 0 = ∞
  · refine ⟨1,?_⟩
    change p.val ∈ stopInfinitySource
    exact resolved_stop_infinity_source f x p h0
  obtain ⟨u,hpu⟩ := OnePoint.ne_infty_iff_exists.mp h0
  by_cases hu : u = 0
  · refine ⟨2,?_⟩
    change p.val ∈ stopZeroSource
    apply resolved_stop_zero_source f x p
    rw [← hpu,hu]
  by_cases h1 : p.val 1 = ∞
  · refine ⟨4,?_⟩
    change p.val ∈ channelSource f false
    exact channel_escape_source f x hx false p u hu hpu.symm
      (by simpa only [Bool.false_eq_true,ite_false] using h1)
  obtain ⟨z,hpz⟩ := OnePoint.ne_infty_iff_exists.mp h1
  by_cases hz : z = 0
  · refine ⟨3,?_⟩
    change p.val ∈ channelSource f true
    apply channel_escape_source f x hx true p u hu hpu.symm
    rw [← hpz,hz]
    rfl
  refine ⟨0,?_⟩
  change p.val ∈ torusSource
  change p.val 0 ≠ ∞ ∧ p.val 1 ≠ ∞ ∧ sphereValue (p.val 0) ≠ 0 ∧ sphereValue (p.val 1) ≠ 0
  rw [← hpu,← hpz]
  exact ⟨OnePoint.coe_ne_infty _,OnePoint.coe_ne_infty _,hu,hz⟩

end HarperSquare.ProveFlow
