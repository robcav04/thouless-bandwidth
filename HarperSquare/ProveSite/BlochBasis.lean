import HarperSquare.ProveSite.Hops
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Proposition 2.1: Fourier reassembly of the magnetic cell. The vectors
below are the vertical Fourier waves and horizontal whole-period waves,
with the site within a period retained as a finite vector coordinate. -/
noncomputable section
open scoped ENNReal InnerProductSpace Topology
open MeasureTheory Filter
namespace HarperSquare.ProveSite

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev BlochTorus := UnitAddTorus (Fin 2)
abbrev blochMeasure : Measure BlochTorus := volume
instance : IsProbabilityMeasure blochMeasure := inferInstanceAs (IsProbabilityMeasure (volume : Measure BlochTorus))
instance : blochMeasure.IsOpenPosMeasure := inferInstanceAs ((volume : Measure BlochTorus).IsOpenPosMeasure)
abbrev Cell (q : ℕ) := EuclideanSpace ℂ (Fin q)
abbrev BlochState (q : ℕ) := Lp (Cell q) 2 blochMeasure

def cellWave (q : ℕ) (i : Fin q × (Fin 2 → ℤ)) : C(BlochTorus, Cell q) :=
  ⟨fun x => UnitAddTorus.mFourier i.2 x • EuclideanSpace.basisFun (Fin q) ℂ i.1,
    by fun_prop⟩

def cellWaveL2 (q : ℕ) (i : Fin q × (Fin 2 → ℤ)) : BlochState q :=
  ContinuousMap.toLp 2 blochMeasure ℂ (cellWave q i)

theorem cellWave_inner (q : ℕ) (i j : Fin q × (Fin 2 → ℤ)) :
    inner ℂ (cellWaveL2 q i) (cellWaveL2 q j)=
      if i=j then 1 else 0 := by
  classical
  rw [L2.inner_def]
  have hae := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) blochMeasure (cellWave q i)
  have hbe := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) blochMeasure (cellWave q j)
  have hi : (∫ x, inner ℂ (cellWaveL2 q i x) (cellWaveL2 q j x) ∂blochMeasure)=
      ∫ x, inner ℂ (cellWave q i x) (cellWave q j x) ∂blochMeasure := by
    apply integral_congr_ae
    filter_upwards [hae,hbe] with x hx hy
    change inner ℂ (ContinuousMap.toLp 2 blochMeasure ℂ (cellWave q i) x)
      (ContinuousMap.toLp 2 blochMeasure ℂ (cellWave q j) x)=_
    rw [hx,hy]
  rw [hi]
  simp only [cellWave,ContinuousMap.coe_mk,inner_smul_left,inner_smul_right]
  rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin q) ℂ).orthonormal]
  by_cases h : i.1=j.1
  · simp only [h,ite_true,mul_one]
    have hF := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin 2)) i.2 j.2
    rw [ContinuousMap.inner_toLp] at hF
    simpa only [Prod.ext_iff,h,true_and] using hF
  · have hn : i≠j := fun hij => h (congrArg Prod.fst hij)
    simp [h,hn]

def cellCoordinate (q : ℕ) (j : Fin q) : Cell q →L[ℂ] ℂ :=
  innerSL ℂ (EuclideanSpace.basisFun (Fin q) ℂ j)

theorem cellWave_component_inner (q : ℕ) (j : Fin q) (n : Fin 2 → ℤ) (v : BlochState q) :
    inner ℂ (UnitAddTorus.mFourierLp 2 n)
      ((cellCoordinate q j).compLp v) = inner ℂ (cellWaveL2 q (j,n)) v := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 n,
    (cellCoordinate q j).coeFn_compLp v,
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) blochMeasure (cellWave q (j,n))] with x hn hv hw
  change inner ℂ (UnitAddTorus.mFourierLp 2 n x) ((cellCoordinate q j).compLp v x)=
    inner ℂ (ContinuousMap.toLp 2 blochMeasure ℂ (cellWave q (j,n)) x) (v x)
  rw [hn,hv,hw]
  simp only [cellWave,ContinuousMap.coe_mk,cellCoordinate,inner_smul_left,innerSL_apply_apply,
    RCLike.inner_apply]
  ring

theorem cellWave_complete (q : ℕ) :
    (Submodule.span ℂ (Set.range (cellWaveL2 q)))ᗮ=⊥ := by
  apply le_antisymm
  · intro v hv
    have hzero (j : Fin q) : (cellCoordinate q j).compLp v=0 := by
      apply UnitAddTorus.mFourierBasis.repr.injective
      apply lp.ext
      funext n
      simp only [HilbertBasis.repr_apply_apply,map_zero,lp.coeFn_zero,Pi.zero_apply]
      rw [UnitAddTorus.coe_mFourierBasis]
      rw [cellWave_component_inner]
      exact (Submodule.mem_orthogonal _ v).mp hv (cellWaveL2 q (j,n))
        (Submodule.subset_span (Set.mem_range_self (j,n)))
    have hz (j : Fin q) : ∀ᵐ x ∂blochMeasure, inner ℂ (EuclideanSpace.basisFun (Fin q) ℂ j) (v x)=0 := by
      have he := (cellCoordinate q j).coeFn_compLp v
      rw [hzero j] at he
      filter_upwards [he,Lp.coeFn_zero ℂ 2 blochMeasure] with x hx h1
      simpa only [h1,cellCoordinate,innerSL_apply_apply,Pi.zero_apply] using hx.symm
    change v=0
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr hz,Lp.coeFn_zero (Cell q) 2 blochMeasure] with x hx h0
    rw [h0]
    apply (EuclideanSpace.basisFun (Fin q) ℂ).repr.injective
    ext j
    simpa only [OrthonormalBasis.repr_apply_apply,map_zero,PiLp.zero_apply,inner_zero_right,
      Pi.zero_apply] using hx j
  · exact bot_le

end HarperSquare.ProveSite
