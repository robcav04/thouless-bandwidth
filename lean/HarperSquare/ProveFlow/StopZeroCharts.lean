import HarperSquare.ProveFlow.StopCharts
import HarperSquare.ProveFlow.StopSequences
import HarperSquare.ProveFlow.HamiltonianCharts

/-! Proposition 7.2, Step 1: the zero stop is obtained from the reciprocal
stopped coordinates by the reciprocity proposition, at the opposite level. -/
noncomputable section
open Set Filter Metric
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

def stopZeroCoord (f : Flux) (p : ResolvedState) : StopAmbient :=
  let v := sphereValue (p 0)
  let z := sphereValue (p 1)
  (v,reciprocityPhase f/z,(1+v^2)*sphereValue (p 3)/(reciprocityPhase f*z))

def stopZeroSource : Set ResolvedState := {p |
  p 0 ≠ ∞ ∧ p 1 ≠ ∞ ∧ p 3 ≠ ∞ ∧
    sphereValue (p 1) ≠ 0 ∧ 1+(sphereValue (p 0))^2 ≠ 0}

def stopZeroReconstruct (f : Flux) (p : StopAmbient) : ResolvedState :=
  let v := p.1
  let z := p.2.1
  let E := p.2.2
  let δ := reciprocityPhase f
  ![(v : OnePoint ℂ),((δ/z:ℂ) : OnePoint ℂ),
    ((v*((δ/z)^2+1):ℂ) : OnePoint ℂ),
    ((E*δ^2/(z*(1+v^2)):ℂ) : OnePoint ℂ),
    sphereInv ((v*δ/((1+v^2)*z):ℂ) : OnePoint ℂ),
    sphereInv ((v*z/((1+v^2)*δ):ℂ) : OnePoint ℂ)]

theorem reciprocityPhase_ne_zero (f : Flux) : reciprocityPhase f ≠ 0 := Complex.exp_ne_zero _

theorem stopZeroCoord_continuousAt (f : Flux) (p : ResolvedState) (hp : p ∈ stopZeroSource) :
    ContinuousAt (stopZeroCoord f) p := by
  have hv : ContinuousAt (fun q : ResolvedState => sphereValue (q 0)) p :=
    (sphereValue_continuousAt _ hp.1).comp_of_eq
      (continuous_apply (0:Fin 6) : Continuous (fun q : ResolvedState => q 0)).continuousAt rfl
  have hz : ContinuousAt (fun q : ResolvedState => sphereValue (q 1)) p :=
    (sphereValue_continuousAt _ hp.2.1).comp_of_eq
      (continuous_apply (1:Fin 6) : Continuous (fun q : ResolvedState => q 1)).continuousAt rfl
  have hL : ContinuousAt (fun q : ResolvedState => sphereValue (q 3)) p :=
    (sphereValue_continuousAt _ hp.2.2.1).comp_of_eq
      (continuous_apply (3:Fin 6) : Continuous (fun q : ResolvedState => q 3)).continuousAt rfl
  exact hv.prodMk ((continuousAt_const.div hz hp.2.2.2.1).prodMk
    (((continuousAt_const.add (hv.pow 2)).mul hL).div (continuousAt_const.mul hz)
      (mul_ne_zero (reciprocityPhase_ne_zero f) hp.2.2.2.1)))

theorem stopZeroSource_open : IsOpen stopZeroSource := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hc0 : Continuous (fun q : ResolvedState => q 0) := continuous_apply 0
  have hc1 : Continuous (fun q : ResolvedState => q 1) := continuous_apply 1
  have hc3 : Continuous (fun q : ResolvedState => q 3) := continuous_apply 3
  have hv := (sphereValue_continuousAt _ hp.1).comp_of_eq hc0.continuousAt rfl
  have hz := (sphereValue_continuousAt _ hp.2.1).comp_of_eq hc1.continuousAt rfl
  filter_upwards [hc0.continuousAt.eventually_ne hp.1,hc1.continuousAt.eventually_ne hp.2.1,
    hc3.continuousAt.eventually_ne hp.2.2.1,hz.eventually_ne hp.2.2.2.1,
    (continuousAt_const.add (hv.pow 2)).eventually_ne hp.2.2.2.2] with q h0 h1 h3 hz hv
  exact ⟨h0,h1,h3,hz,hv⟩

theorem stopZeroCoord_mem (f : Flux) (p : ResolvedState) (hp : p ∈ stopZeroSource) :
    stopZeroCoord f p ∈ stopAmbientDomain :=
  ⟨div_ne_zero (reciprocityPhase_ne_zero f) hp.2.2.2.1,hp.2.2.2.2⟩

theorem stopZeroReconstruct_continuousOn (f : Flux) :
    ContinuousOn (stopZeroReconstruct f) stopAmbientDomain := by
  have hv : Continuous (fun p : StopAmbient => p.1) := continuous_fst
  have hz : Continuous (fun p : StopAmbient => p.2.1) := continuous_fst.comp continuous_snd
  have hE : Continuous (fun p : StopAmbient => p.2.2) := continuous_snd.comp continuous_snd
  have hden : Continuous (fun p : StopAmbient => 1+p.1^2) := by fun_prop
  have hs : Continuous ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe.continuous
  have hZ : ContinuousOn (fun p : StopAmbient => reciprocityPhase f/p.2.1) stopAmbientDomain :=
    continuousOn_const.div hz.continuousOn (fun p hp => hp.1)
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact (hs.comp hv).continuousOn
  · exact hs.continuousOn.comp hZ (fun _ _ => mem_univ _)
  · exact hs.continuousOn.comp (hv.continuousOn.mul ((hZ.pow 2).add continuousOn_const))
      (fun _ _ => mem_univ _)
  · exact hs.continuousOn.comp
      ((hE.mul continuous_const).continuousOn.div (hz.mul hden).continuousOn
        (fun p hp => mul_ne_zero hp.1 hp.2)) (fun _ _ => mem_univ _)
  · exact sphereInv_continuous.continuousOn.comp (hs.continuousOn.comp
      ((hv.mul continuous_const).continuousOn.div (hden.mul hz).continuousOn
        (fun p hp => mul_ne_zero hp.2 hp.1)) (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
  · exact sphereInv_continuous.continuousOn.comp (hs.continuousOn.comp
      ((hv.mul hz).continuousOn.div (hden.mul continuous_const).continuousOn
        (fun p hp => mul_ne_zero hp.2 (reciprocityPhase_ne_zero f)))
      (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)

theorem stopZeroReconstruct_source (f : Flux) (q : StopAmbient) (hq : q ∈ stopAmbientDomain) :
    stopZeroReconstruct f q ∈ stopZeroSource := by
  change (q.1 : OnePoint ℂ) ≠ ∞ ∧ ((reciprocityPhase f/q.2.1:ℂ) : OnePoint ℂ) ≠ ∞ ∧
    ((q.2.2*(reciprocityPhase f)^2/(q.2.1*(1+q.1^2)):ℂ) : OnePoint ℂ) ≠ ∞ ∧
    sphereValue ((reciprocityPhase f/q.2.1:ℂ) : OnePoint ℂ) ≠ 0 ∧
    1+(sphereValue (q.1 : OnePoint ℂ))^2 ≠ 0
  simp only [sphereValue_coe]
  exact ⟨OnePoint.coe_ne_infty _,OnePoint.coe_ne_infty _,OnePoint.coe_ne_infty _,
    div_ne_zero (reciprocityPhase_ne_zero f) hq.1,hq.2⟩

theorem stopZeroCoord_reconstruct (f : Flux) (q : StopAmbient) (hq : q ∈ stopAmbientDomain) :
    stopZeroCoord f (stopZeroReconstruct f q) = q := by
  change (sphereValue (q.1 : OnePoint ℂ),
    reciprocityPhase f/sphereValue ((reciprocityPhase f/q.2.1:ℂ) : OnePoint ℂ),
    (1+(sphereValue (q.1 : OnePoint ℂ))^2)*
      sphereValue ((q.2.2*(reciprocityPhase f)^2/(q.2.1*(1+q.1^2)):ℂ) : OnePoint ℂ)/
      (reciprocityPhase f*sphereValue ((reciprocityPhase f/q.2.1:ℂ) : OnePoint ℂ))) = q
  simp only [sphereValue_coe]
  ext <;> (try rfl) <;> field_simp [hq.1,hq.2,reciprocityPhase_ne_zero f] <;> ring

theorem stopZeroCoord_levelState (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    stopZeroCoord f (levelState f u z) =
      (u,reciprocityPhase f/z,r u⁻¹*(reciprocityPhase f/z+(reciprocityPhase f/z)⁻¹)) := by
  change (sphereValue (u : OnePoint ℂ),reciprocityPhase f/sphereValue (z : OnePoint ℂ),
    (1+(sphereValue (u : OnePoint ℂ))^2)*
      sphereValue (((z^2+(reciprocityPhase f)^2)/u:ℂ) : OnePoint ℂ)/
      (reciprocityPhase f*sphereValue (z : OnePoint ℂ))) = _
  simp only [sphereValue_coe]
  apply congrArg (fun E : ℂ => (u,reciprocityPhase f/z,E))
  simp only [r,inv_inv]
  field_simp [hu,hz,reciprocityPhase_ne_zero f] <;> ring

theorem stopZeroReconstruct_torus (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (hv : 1+u^2 ≠ 0) :
    stopZeroReconstruct f
      (u,reciprocityPhase f/z,r u⁻¹*(reciprocityPhase f/z+(reciprocityPhase f/z)⁻¹)) =
      levelState f u z := by
  have hδ := reciprocityPhase_ne_zero f
  have hδz : reciprocityPhase f/(reciprocityPhase f/z) = z := by field_simp [hδ,hz]
  have hz' : reciprocityPhase f/z ≠ 0 := div_ne_zero hδ hz
  have h4 : u*reciprocityPhase f/((1+u^2)*(reciprocityPhase f/z)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hu hδ) (mul_ne_zero hv hz')
  have h5 : u*(reciprocityPhase f/z)/((1+u^2)*reciprocityPhase f) ≠ 0 :=
    div_ne_zero (mul_ne_zero hu hz') (mul_ne_zero hv hδ)
  ext i
  fin_cases i
  · rfl
  · change ((reciprocityPhase f/(reciprocityPhase f/z):ℂ) : OnePoint ℂ) = (z : OnePoint ℂ)
    rw [hδz]
  · change ((u*((reciprocityPhase f/(reciprocityPhase f/z))^2+1):ℂ) : OnePoint ℂ) = _
    rw [hδz]
    rfl
  · change ((r u⁻¹*(reciprocityPhase f/z+(reciprocityPhase f/z)⁻¹)*(reciprocityPhase f)^2/
      ((reciprocityPhase f/z)*(1+u^2)):ℂ) : OnePoint ℂ) =
        (((z^2+(reciprocityPhase f)^2)/u:ℂ) : OnePoint ℂ)
    congr 1
    simp only [r,inv_inv]
    field_simp [hu,hz,hδ,hv] <;> ring
  · change sphereInv ((u*reciprocityPhase f/((1+u^2)*(reciprocityPhase f/z)):ℂ) : OnePoint ℂ) =
      ((r u/z:ℂ) : OnePoint ℂ)
    rw [sphereInv_coe _ h4]
    congr 1
    simp only [r]
    field_simp [hu,hz,hδ,hv] <;> ring
  · change sphereInv ((u*(reciprocityPhase f/z)/((1+u^2)*reciprocityPhase f):ℂ) : OnePoint ℂ) =
      ((r u*z:ℂ) : OnePoint ℂ)
    rw [sphereInv_coe _ h5]
    congr 1
    simp only [r]
    field_simp [hu,hz,hδ,hv] <;> ring

theorem stopZero_reconstruction_on_level (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val ∈ stopZeroSource) : stopZeroReconstruct f (stopZeroCoord f p.val) = p.val := by
  apply Eq.symm
  apply reconstruction_on_closure
    (range (fun a : TorusLevel f x => levelState f a.val.1 a.val.2))
    stopZeroSource stopZeroSource_open (stopZeroCoord f) (stopZeroReconstruct f) id
    (heq := ?_) (p := p.val) p.property hp (stopZeroCoord_continuousAt f p.val hp)
    (stopZeroReconstruct_continuousOn f |>.continuousAt
      (stopAmbientDomain_open.mem_nhds (stopZeroCoord_mem f p.val hp))) continuousAt_id
  intro q hq hqU
  obtain ⟨a,rfl⟩ := hq
  rw [stopZeroCoord_levelState f a.val.1 a.val.2 a.property.1 a.property.2.1]
  have hv : 1+a.val.1^2 ≠ 0 := by
    have hh := hqU.2.2.2.2
    change 1+(sphereValue (a.val.1 : OnePoint ℂ))^2 ≠ 0 at hh
    simpa only [sphereValue_coe] using hh
  exact (stopZeroReconstruct_torus f a.val.1 a.val.2 a.property.1 a.property.2.1 hv).symm

theorem stopZero_constraint_on_level (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val ∈ stopZeroSource) : stopConstraint (stopZeroCoord f p.val) = 0 := by
  apply Eq.symm
  apply reconstruction_on_closure
    (range (fun a : TorusLevel f x => levelState f a.val.1 a.val.2))
    stopZeroSource stopZeroSource_open (stopZeroCoord f) stopConstraint (fun _ => (0:ℂ))
    (heq := ?_) (p := p.val) p.property hp (stopZeroCoord_continuousAt f p.val hp)
    ((stopConstraint_analytic _ (stopZeroCoord_mem f p.val hp)).continuousAt) continuousAt_const
  intro q hq hqU
  obtain ⟨a,rfl⟩ := hq
  rw [stopZeroCoord_levelState f a.val.1 a.val.2 a.property.1 a.property.2.1]
  have hv : 1+a.val.1^2 ≠ 0 := by
    have hh := hqU.2.2.2.2
    change 1+(sphereValue (a.val.1 : OnePoint ℂ))^2 ≠ 0 at hh
    simpa only [sphereValue_coe] using hh
  dsimp only [stopConstraint,r]
  field_simp [a.property.1,a.property.2.1,hv,reciprocityPhase_ne_zero f] <;> ring

theorem stopZero_trace_on_level (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val ∈ stopZeroSource) :
    StopProofs.resolvedTrace f (stopZeroCoord f p.val) = (4*((-x:ℝ):ℂ)) := by
  apply Eq.symm
  apply reconstruction_on_closure
    (range (fun a : TorusLevel f x => levelState f a.val.1 a.val.2))
    stopZeroSource stopZeroSource_open (stopZeroCoord f) (StopProofs.resolvedTrace f)
    (fun _ => (4*((-x:ℝ):ℂ))) (heq := ?_) (p := p.val) p.property hp
    (stopZeroCoord_continuousAt f p.val hp)
    ((StopProofs.resolvedTrace_analytic f _).continuousAt) continuousAt_const
  intro q hq hqU
  obtain ⟨a,rfl⟩ := hq
  rw [stopZeroCoord_levelState f a.val.1 a.val.2 a.property.1 a.property.2.1]
  have ht := StopProofs.D_resolvedTrace f a.val.1⁻¹ (reciprocityPhase f/a.val.2)
    (inv_ne_zero a.property.1) (div_ne_zero (reciprocityPhase_ne_zero f) a.property.2.1)
  simp only [inv_inv] at ht
  rw [← ht,(prop7_reciprocity f a.val.1 a.val.2 a.property.1 a.property.2.1).1,a.property.2.2]
  simp only [Complex.ofReal_neg,mul_neg]

theorem stopZero_embedding (f : Flux) (x : ℝ) :
    Topology.IsEmbedding (fun p : {p : ResolvedLevel f x | p.val ∈ stopZeroSource} =>
      stopZeroCoord f p.val.val) := by
  have hc : Continuous (fun p : {p : ResolvedLevel f x | p.val ∈ stopZeroSource} =>
      stopZeroCoord f p.val.val) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hi : Continuous (fun q : {p : ResolvedLevel f x | p.val ∈ stopZeroSource} => q.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (stopZeroCoord_continuousAt f p.val.val p.property).comp_of_eq hi.continuousAt rfl
  exact embedding_of_reconstruction_on
    (fun p : {p : ResolvedLevel f x | p.val ∈ stopZeroSource} => p.val.val)
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
    (fun p => stopZeroCoord f p.val.val) (stopZeroReconstruct f) stopAmbientDomain hc
    (fun p => stopZeroCoord_mem f p.val.val p.property) (stopZeroReconstruct_continuousOn f)
    (fun p => stopZero_reconstruction_on_level f x p.val p.property)

theorem resolved_stop_zero_source (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val 0 = ((0:ℂ) : OnePoint ℂ)) : p.val ∈ stopZeroSource := by
  obtain ⟨a,ha⟩ := resolved_level_sequence f x p
  let u : ℕ → ℂ := fun n => (a n).val.1
  let z : ℕ → ℂ := fun n => (a n).val.2
  let Z : ℕ → ℂ := fun n => reciprocityPhase f/z n
  have hu (n : ℕ) : u n ≠ 0 := (a n).property.1
  have hz (n : ℕ) : z n ≠ 0 := (a n).property.2.1
  have hZn (n : ℕ) : Z n ≠ 0 := div_ne_zero (reciprocityPhase_ne_zero f) (hz n)
  have hlevel (n : ℕ) : D f (u n)⁻¹ (Z n) = (4*((-x:ℝ):ℂ)) := by
    rw [(prop7_reciprocity f (u n) (z n) (hu n) (hz n)).1,(a n).property.2.2]
    simp only [Complex.ofReal_neg,mul_neg]
  have h0 := ((continuous_apply 0).tendsto p.val).comp ha
  change Tendsto (fun n => (u n : OnePoint ℂ)) atTop (𝓝 (p.val 0)) at h0
  rw [hp] at h0
  have hv : Tendsto u atTop (𝓝 0) :=
    sphere_limit_value u ((0:ℂ) : OnePoint ℂ) (OnePoint.coe_ne_infty 0) h0
  obtain ⟨s,E,φ,hφ,hZφ,heφ,hsign,hE⟩ := stopped_sequence_subsequence f (-x) u Z hv hu hZn hlevel
  have hs : s ≠ 0 := by rcases hsign with rfl | rfl <;> simp
  have hvφ := hv.comp hφ.tendsto_atTop
  have hzφ : Tendsto (z ∘ φ) atTop (𝓝 (reciprocityPhase f/s)) := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => reciprocityPhase f) atTop
      (𝓝 (reciprocityPhase f))).div hZφ hs
    apply hh.congr'
    exact Eventually.of_forall fun n => by dsimp [Z]; field_simp [reciprocityPhase_ne_zero f,hz (φ n)]
  have h1 := ((continuous_apply 1).tendsto p.val).comp ha
  change Tendsto (fun n => (z n : OnePoint ℂ)) atTop (𝓝 (p.val 1)) at h1
  have hp1 : p.val 1 = ((reciprocityPhase f/s:ℂ) : OnePoint ℂ) := tendsto_nhds_unique
    (h1.comp hφ.tendsto_atTop) (OnePoint.isOpenEmbedding_coe.continuous.continuousAt.tendsto.comp hzφ)
  have hd : Tendsto (fun n => 1+(u (φ n))^2) atTop (𝓝 (1:ℂ)) := by
    simpa only [Function.comp_def,zero_pow (by norm_num : 2 ≠ 0),add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 1)).add (hvφ.pow 2)
  have hden : ∀ᶠ n in atTop, 1+(u (φ n))^2 ≠ 0 := hd.eventually_ne one_ne_zero
  have hdenlim : Tendsto (fun n => Z (φ n)*(1+(u (φ n))^2)) atTop (𝓝 s) := by
    simpa only [Function.comp_def,mul_one] using hZφ.mul hd
  have hratio := (heφ.mul_const ((reciprocityPhase f)^2)).div hdenlim hs
  have hL : Tendsto (fun n => ((z (φ n))^2+(reciprocityPhase f)^2)/u (φ n)) atTop
      (𝓝 (E*(reciprocityPhase f)^2/s)) := by
    apply hratio.congr'
    filter_upwards [hden] with n hn
    dsimp only [Z,r,Pi.div_def,Pi.mul_def,Function.comp_def]
    field_simp [hu (φ n),hz (φ n),reciprocityPhase_ne_zero f,hn] <;> ring
  have h3 := ((continuous_apply 3).tendsto p.val).comp ha
  change Tendsto (fun n => ((((z n)^2+(reciprocityPhase f)^2)/u n:ℂ) : OnePoint ℂ))
    atTop (𝓝 (p.val 3)) at h3
  have hp3 : p.val 3 = ((E*(reciprocityPhase f)^2/s:ℂ) : OnePoint ℂ) := tendsto_nhds_unique
    (h3.comp hφ.tendsto_atTop) (OnePoint.isOpenEmbedding_coe.continuous.continuousAt.tendsto.comp hL)
  change p.val 0 ≠ ∞ ∧ p.val 1 ≠ ∞ ∧ p.val 3 ≠ ∞ ∧ sphereValue (p.val 1) ≠ 0 ∧
    1+(sphereValue (p.val 0))^2 ≠ 0
  rw [hp,hp1,hp3]
  simp only [sphereValue_coe,zero_pow (by norm_num : 2 ≠ 0),add_zero]
  exact ⟨OnePoint.coe_ne_infty _,OnePoint.coe_ne_infty _,OnePoint.coe_ne_infty _,
    div_ne_zero (reciprocityPhase_ne_zero f) hs,one_ne_zero⟩

end HarperSquare.ProveFlow
