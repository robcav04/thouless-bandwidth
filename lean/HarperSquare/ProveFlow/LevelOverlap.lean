import HarperSquare.ProveFlow.LevelAtlas
import HarperSquare.ProveFlow.GermChartBasics

noncomputable section
open Set Filter
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

theorem sphereValue_ne_zero_iff (p : OnePoint ℂ) (hp : p ≠ ∞) :
    sphereValue p ≠ 0 ↔ p ≠ ((0:ℂ) : OnePoint ℂ) := by
  cases p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => simp only [sphereValue_coe,ne_eq,OnePoint.coe_eq_coe]

theorem sphere_ne_zero_of_value (p : OnePoint ℂ) (hp : sphereValue p ≠ 0) :
    p ≠ ((0:ℂ) : OnePoint ℂ) := by
  intro h
  apply hp
  rw [h,sphereValue_coe]

theorem torusSource_of_regular (p : ResolvedState) (hu : p 0 ≠ ∞)
    (hu₀ : p 0 ≠ ((0:ℂ) : OnePoint ℂ)) (hz : p 1 ≠ ∞)
    (hz₀ : p 1 ≠ ((0:ℂ) : OnePoint ℂ)) : p ∈ torusSource :=
  ⟨hu,hz,(sphereValue_ne_zero_iff _ hu).mpr hu₀,(sphereValue_ne_zero_iff _ hz).mpr hz₀⟩

theorem stopInfinity_source_u_ne_zero (p : ResolvedState) (hp : p ∈ stopInfinitySource) :
    p 0 ≠ ((0:ℂ) : OnePoint ℂ) := by
  intro h
  apply hp.1
  rw [h,sphereInv_zero]

theorem channel_source_u_regular (f : Flux) (c : Bool) (p : ResolvedState) (hp : p ∈ channelSource f c) :
    p 0 ≠ ∞ ∧ p 0 ≠ ((0:ℂ) : OnePoint ℂ) :=
  ⟨hp.1,sphere_ne_zero_of_value _ hp.2.2.1⟩

theorem channel_zero_source_z_finite (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val ∈ channelSource f true) : p.val 1 ≠ ∞ := by
  have hh := congrFun (channel_reconstruction_on_level f x true p hp) (1:Fin 6)
  change ((r (channelCoord true p.val).1/(channelCoord true p.val).2:ℂ) : OnePoint ℂ) = p.val 1 at hh
  rw [← hh]
  exact OnePoint.coe_ne_infty _

theorem channel_infinity_source_z_nonzero (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val ∈ channelSource f false) : p.val 1 ≠ ((0:ℂ) : OnePoint ℂ) := by
  have hh := congrFun (channel_reconstruction_on_level f x false p hp) (1:Fin 6)
  change sphereInv ((r (channelCoord false p.val).1/(channelCoord false p.val).2:ℂ) : OnePoint ℂ) = p.val 1 at hh
  intro hz
  have h := congrArg sphereInv (hh.trans hz)
  rw [sphereInv_involutive _,sphereInv_zero] at h
  exact OnePoint.coe_ne_infty _ h

theorem stop_sources_overlap_torus (p : ResolvedState) (hi : p ∈ stopInfinitySource)
    (hz : p ∈ stopZeroSource) : p ∈ torusSource :=
  torusSource_of_regular p hz.1 (stopInfinity_source_u_ne_zero p hi) hi.2.1
    (sphere_ne_zero_of_value _ hi.2.2.2.1)

theorem stopInfinity_channel_overlap_torus (f : Flux) (x : ℝ) (c : Bool) (p : ResolvedLevel f x)
    (hi : p.val ∈ stopInfinitySource) (hc : p.val ∈ channelSource f c) : p.val ∈ torusSource :=
  torusSource_of_regular p.val (channel_source_u_regular f c p.val hc).1
    (channel_source_u_regular f c p.val hc).2 hi.2.1 (sphere_ne_zero_of_value _ hi.2.2.2.1)

theorem stopZero_channel_overlap_torus (f : Flux) (x : ℝ) (c : Bool) (p : ResolvedLevel f x)
    (hz : p.val ∈ stopZeroSource) (hc : p.val ∈ channelSource f c) : p.val ∈ torusSource :=
  torusSource_of_regular p.val (channel_source_u_regular f c p.val hc).1
    (channel_source_u_regular f c p.val hc).2 hz.2.1 (sphere_ne_zero_of_value _ hz.2.2.2.1)

theorem channel_sources_overlap_torus (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hzero : p.val ∈ channelSource f true) (hinf : p.val ∈ channelSource f false) : p.val ∈ torusSource :=
  torusSource_of_regular p.val (channel_source_u_regular f true p.val hzero).1
    (channel_source_u_regular f true p.val hzero).2 (channel_zero_source_z_finite f x p hzero)
    (channel_infinity_source_z_nonzero f x p hinf)

/-- The four boundary families are disjoint. Distinct ambient chart types
can therefore overlap only in the original torus chart, where their vector
fields are compared using the printed coordinate changes. -/
theorem levelCharts_distinct_overlap_torus (f : Flux) (x : ℝ) (hx : |x| < 1)
    (i j : Fin 5) (p : ResolvedLevel f x) (hij : i ≠ j)
    (hi : p ∈ (levelCharts f x hx i).source) (hj : p ∈ (levelCharts f x hx j).source) :
    p.val ∈ torusSource := by
  fin_cases i <;> fin_cases j <;> first
  | exact (hij rfl).elim
  | exact hi
  | exact hj
  | exact stop_sources_overlap_torus p.val hi hj
  | exact stop_sources_overlap_torus p.val hj hi
  | exact stopInfinity_channel_overlap_torus f x true p hi hj
  | exact stopInfinity_channel_overlap_torus f x true p hj hi
  | exact stopInfinity_channel_overlap_torus f x false p hi hj
  | exact stopInfinity_channel_overlap_torus f x false p hj hi
  | exact stopZero_channel_overlap_torus f x true p hi hj
  | exact stopZero_channel_overlap_torus f x true p hj hi
  | exact stopZero_channel_overlap_torus f x false p hi hj
  | exact stopZero_channel_overlap_torus f x false p hj hi
  | exact channel_sources_overlap_torus f x p hi hj
  | exact channel_sources_overlap_torus f x p hj hi

end HarperSquare.ProveFlow
