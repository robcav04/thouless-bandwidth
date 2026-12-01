import HarperSquare.ProveEdges.TouchRolle
import HarperSquare.EdgeSteps.EnergyPrerequisites

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.ProveEdges

def touchingMass (f : Flux) (s : ℝ) : ℝ :=
  ∑ E ∈ (levelRoots f s).filter (fun E => (P f).derivative.eval E = 0),
    (f.q:ℝ)/(4*Real.sqrt (|(P f).derivative.derivative.eval E/4|))

lemma touchingMass_nonnegative (f : Flux) (s : ℝ) : 0 ≤ touchingMass f s := by
  apply Finset.sum_nonneg
  intro E _
  positivity

/-- The real part of the indented contour after coarea and the reciprocal
substitution, in its weighted form: Proposition 9.2, Step 3. -/
def TouchContourBalance (f : Flux) : Prop :=
  ∀ x ∈ band, weightedHeight f x =
    FoldProofs.continuousFoldHeight (densityMeasure (foldDensity f)) x+
      touchingMass f (-1)*(1-x)+touchingMass f 1*(1+x)

lemma fold_no_other_atoms (f : Flux) (a : ℝ) (hm : a ≠ -1) (hp : a ≠ 1) : fold f {a} = 0 := by
  simp [fold, densityMeasure, Measure.add_apply,
    withDensity_apply _ (measurableSet_singleton a), hm, hp, Ne.symm hm, Ne.symm hp]
  <;> norm_num [Pi.single_apply]

/-- Dominated convergence of the exterior kernel and the two endpoint
terms in Proposition 9.2, Step 3. Its explicit input is the contour
balance; no harmonic-balance representation is used. -/
lemma endpoint_masses_from_contour_balance (f : Flux) (hbal : TouchContourBalance f) :
    (fold f {(-1:ℝ)}).toReal = touchingMass f (-1) ∧
    (fold f {(1:ℝ)}).toReal = touchingMass f 1 ∧
    (∀ s : ℝ, (s = -1 ∨ s = 1) → Tendsto (weightedHeight f) (𝓝[band] s)
      (𝓝 (2*(fold f {s}).toReal))) := by
  let K := FoldProofs.continuousFoldHeight (densityMeasure (foldDensity f))
  let A : ℝ → ℝ := fun x => K x+touchingMass f (-1)*(1-x)+touchingMass f 1*(1+x)
  have hc : ContinuousOn A closedBand :=
    ((prop2_exterior_height_continuous f).add
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).add
      (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
  have hends : K (-1) = 0 ∧ K 1 = 0 := prop2_exterior_height_endpoints f
  have hlim (s : ℝ) (hs : s ∈ closedBand) :
      Tendsto (weightedHeight f) (𝓝[band] s) (𝓝 (A s)) := by
    have ht := (hc s hs).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hbal x hx).symm
  have hm : Tendsto (weightedHeight f) (𝓝[band] (-1:ℝ)) (𝓝 (2*touchingMass f (-1))) := by
    have he : A (-1) = 2*touchingMass f (-1) := by dsimp [A]; rw [hends.1]; ring
    simpa only [he] using hlim (-1) (by constructor <;> norm_num)
  have hp : Tendsto (weightedHeight f) (𝓝[band] (1:ℝ)) (𝓝 (2*touchingMass f 1)) := by
    have he : A 1 = 2*touchingMass f 1 := by dsimp [A]; rw [hends.2]; ring
    simpa only [he] using hlim 1 (by constructor <;> norm_num)
  have hm' : Tendsto (weightedHeight f) (𝓝[>] (-1:ℝ)) (𝓝 (2*touchingMass f (-1))) := by
    simpa only [band, nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1:ℝ) < 1)] using hm
  have hp' : Tendsto (weightedHeight f) (𝓝[<] (1:ℝ)) (𝓝 (2*touchingMass f 1)) := by
    simpa only [band, nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (-1:ℝ) < 1)] using hp
  have hem : edgeHeight f false = 2*touchingMass f (-1) := by
    simpa [edgeHeight] using hm'.limUnder_eq
  have hep : edgeHeight f true = 2*touchingMass f 1 := by
    simpa only [edgeHeight, ite_true] using hp'.limUnder_eq
  have hfm : (fold f {(-1:ℝ)}).toReal = touchingMass f (-1) := by
    have hnonneg := touchingMass_nonnegative f (-1)
    rw [(prop2_fold_atoms f).1, hem, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hfp : (fold f {(1:ℝ)}).toReal = touchingMass f 1 := by
    have hnonneg := touchingMass_nonnegative f 1
    rw [(prop2_fold_atoms f).2, hep, ENNReal.toReal_ofReal (by positivity)]
    ring
  refine ⟨hfm, hfp, ?_⟩
  intro s hs
  rcases hs with rfl | rfl
  · simpa only [hfm] using hm
  · simpa only [hfp] using hp

end HarperSquare.ProveEdges
