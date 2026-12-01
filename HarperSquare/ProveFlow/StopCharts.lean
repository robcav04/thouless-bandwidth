import HarperSquare.ProveFlow.ResolvedLevel
import HarperSquare.ProveFlow.Sphere
import HarperSquare.ProveFlow.GraphClosure
import HarperSquare.ProveFlow.ResolvedEquations

noncomputable section
open Set Filter Metric
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

def stopInfinityCoord (p : ResolvedState) : StopAmbient :=
  let v := sphereValue (sphereInv (p 0))
  let z := sphereValue (p 1)
  (v,z,(1+v^2)*sphereValue (p 2)/z)

def stopInfinitySource : Set ResolvedState := {p |
  sphereInv (p 0) ≠ ∞ ∧ p 1 ≠ ∞ ∧ p 2 ≠ ∞ ∧
    sphereValue (p 1) ≠ 0 ∧ 1+(sphereValue (sphereInv (p 0)))^2 ≠ 0}

def stopAmbientDomain : Set StopAmbient := {p | p.2.1 ≠ 0 ∧ 1+p.1^2 ≠ 0}

def stopInfinityReconstruct (f : Flux) (p : StopAmbient) : ResolvedState :=
  let v := p.1
  let z := p.2.1
  let E := p.2.2
  ![sphereInv ((v:ℂ) : OnePoint ℂ),(z : OnePoint ℂ),
    ((E*z/(1+v^2):ℂ) : OnePoint ℂ),
    ((v*(z^2+(reciprocityPhase f)^2):ℂ) : OnePoint ℂ),
    sphereInv ((v*z/(1+v^2):ℂ) : OnePoint ℂ),
    sphereInv ((v/((1+v^2)*z):ℂ) : OnePoint ℂ)]

theorem stopInfinityCoord_continuousAt (p : ResolvedState) (hp : p ∈ stopInfinitySource) :
    ContinuousAt stopInfinityCoord p := by
  have h0 : Continuous (fun q : ResolvedState => sphereInv (q 0)) :=
    sphereInv_continuous.comp (continuous_apply 0)
  have hv : ContinuousAt (fun p : ResolvedState => sphereValue (sphereInv (p 0))) p :=
    (sphereValue_continuousAt _ hp.1).comp_of_eq h0.continuousAt rfl
  have hz : ContinuousAt (fun p : ResolvedState => sphereValue (p 1)) p :=
    (sphereValue_continuousAt _ hp.2.1).comp_of_eq
      (continuous_apply (1:Fin 6) : Continuous (fun q : ResolvedState => q 1)).continuousAt rfl
  have hL : ContinuousAt (fun p : ResolvedState => sphereValue (p 2)) p :=
    (sphereValue_continuousAt _ hp.2.2.1).comp_of_eq
      (continuous_apply (2:Fin 6) : Continuous (fun q : ResolvedState => q 2)).continuousAt rfl
  exact hv.prodMk (hz.prodMk (((continuousAt_const.add (hv.pow 2)).mul hL).div hz hp.2.2.2.1))

theorem stopInfinitySource_open : IsOpen stopInfinitySource := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hc0 : Continuous (fun q : ResolvedState => sphereInv (q 0)) :=
    sphereInv_continuous.comp (continuous_apply 0)
  have hv : ContinuousAt (fun p : ResolvedState => sphereValue (sphereInv (p 0))) p :=
    (sphereValue_continuousAt _ hp.1).comp_of_eq hc0.continuousAt rfl
  have hz : ContinuousAt (fun p : ResolvedState => sphereValue (p 1)) p :=
    (sphereValue_continuousAt _ hp.2.1).comp_of_eq
      (continuous_apply (1:Fin 6) : Continuous (fun q : ResolvedState => q 1)).continuousAt rfl
  have h0 := hc0.continuousAt.eventually_ne hp.1
  have h1 := (continuous_apply (1:Fin 6) : Continuous (fun q : ResolvedState => q 1)).continuousAt.eventually_ne hp.2.1
  have h2 := (continuous_apply (2:Fin 6) : Continuous (fun q : ResolvedState => q 2)).continuousAt.eventually_ne hp.2.2.1
  have hzn := hz.eventually_ne hp.2.2.2.1
  have hvn := (continuousAt_const.add (hv.pow 2)).eventually_ne hp.2.2.2.2
  filter_upwards [h0,h1,h2,hzn,hvn] with q hq0 hq1 hq2 hqz hqv
  exact ⟨hq0,hq1,hq2,hqz,hqv⟩

theorem stopAmbientDomain_open : IsOpen stopAmbientDomain := by
  have hz : Continuous (fun p : StopAmbient => p.2.1) := continuous_fst.comp continuous_snd
  have hv : Continuous (fun p : StopAmbient => 1+p.1^2) := by fun_prop
  exact (isOpen_ne_fun hz continuous_const).inter (isOpen_ne_fun hv continuous_const)

theorem stopInfinityCoord_mem (p : ResolvedState) (hp : p ∈ stopInfinitySource) :
    stopInfinityCoord p ∈ stopAmbientDomain := ⟨hp.2.2.2.1,hp.2.2.2.2⟩

theorem stopInfinityReconstruct_continuousOn (f : Flux) :
    ContinuousOn (stopInfinityReconstruct f) stopAmbientDomain := by
  have hv : Continuous (fun p : StopAmbient => p.1) := continuous_fst
  have hz : Continuous (fun p : StopAmbient => p.2.1) := continuous_fst.comp continuous_snd
  have hE : Continuous (fun p : StopAmbient => p.2.2) := continuous_snd.comp continuous_snd
  have hden : Continuous (fun p : StopAmbient => 1+p.1^2) := by fun_prop
  have hs : Continuous ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe.continuous
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact (sphereInv_continuous.comp (hs.comp hv)).continuousOn
  · exact (hs.comp hz).continuousOn
  · exact hs.continuousOn.comp
      ((hE.mul hz).continuousOn.div hden.continuousOn (fun p hp => hp.2)) (fun _ _ => mem_univ _)
  · exact (hs.comp (hv.mul ((hz.pow 2).add continuous_const))).continuousOn
  · exact sphereInv_continuous.continuousOn.comp
      (hs.continuousOn.comp ((hv.mul hz).continuousOn.div hden.continuousOn
        (fun p hp => hp.2)) (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
  · exact sphereInv_continuous.continuousOn.comp
      (hs.continuousOn.comp (hv.continuousOn.div (hden.mul hz).continuousOn
        (fun p hp => mul_ne_zero hp.2 hp.1)) (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)

theorem stopInfinityReconstruct_source (f : Flux) (p : StopAmbient) (hp : p ∈ stopAmbientDomain) :
    stopInfinityReconstruct f p ∈ stopInfinitySource := by
  change sphereInv (sphereInv ((p.1:ℂ) : OnePoint ℂ)) ≠ ∞ ∧
    (p.2.1 : OnePoint ℂ) ≠ ∞ ∧ ((p.2.2*p.2.1/(1+p.1^2):ℂ) : OnePoint ℂ) ≠ ∞ ∧
    sphereValue (p.2.1 : OnePoint ℂ) ≠ 0 ∧
    1+(sphereValue (sphereInv (sphereInv ((p.1:ℂ) : OnePoint ℂ))))^2 ≠ 0
  rw [sphereInv_involutive ((p.1:ℂ) : OnePoint ℂ)]
  simp only [sphereValue_coe]
  exact ⟨OnePoint.coe_ne_infty p.1,OnePoint.coe_ne_infty p.2.1,
    OnePoint.coe_ne_infty _,hp.1,hp.2⟩

theorem stopInfinityCoord_reconstruct (f : Flux) (p : StopAmbient) (hp : p ∈ stopAmbientDomain) :
    stopInfinityCoord (stopInfinityReconstruct f p) = p := by
  change (sphereValue (sphereInv (sphereInv ((p.1:ℂ) : OnePoint ℂ))),
    sphereValue (p.2.1 : OnePoint ℂ),
    (1+(sphereValue (sphereInv (sphereInv ((p.1:ℂ) : OnePoint ℂ))))^2)*
      sphereValue ((p.2.2*p.2.1/(1+p.1^2):ℂ) : OnePoint ℂ)/sphereValue (p.2.1 : OnePoint ℂ)) = p
  rw [sphereInv_involutive ((p.1:ℂ) : OnePoint ℂ)]
  simp only [sphereValue_coe]
  ext <;> (try rfl)
  change (1+p.1^2)*(p.2.2*p.2.1/(1+p.1^2))/p.2.1 = p.2.2
  field_simp [hp.1,hp.2] <;> ring

theorem embedding_of_reconstruction_on {X A B : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] (ι : X → A) (hι : Topology.IsEmbedding ι)
    (f : X → B) (g : B → A) (U : Set B) (hf : Continuous f)
    (hmem : ∀ x, f x ∈ U) (hg : ContinuousOn g U) (hgf : ∀ p, g (f p) = ι p) :
    Topology.IsEmbedding f := by
  let fU : X → U := fun p => ⟨f p,hmem p⟩
  have he := embedding_of_reconstruction ι hι fU (fun u : U => g u)
    (hf.subtype_mk _) (continuousOn_iff_continuous_domRestrict.mp hg) hgf
  exact Topology.IsEmbedding.subtypeVal.comp he

theorem stopInfinityCoord_levelState (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    stopInfinityCoord (levelState f u z) = (u⁻¹,z,r u*(z+z⁻¹)) := by
  change (sphereValue (sphereInv (u : OnePoint ℂ)),sphereValue (z : OnePoint ℂ),
    (1+(sphereValue (sphereInv (u : OnePoint ℂ)))^2)*
      sphereValue ((u*(z^2+1):ℂ) : OnePoint ℂ)/sphereValue (z : OnePoint ℂ)) = _
  simp only [sphereInv_coe u hu,sphereValue_coe]
  apply congrArg (fun E : ℂ => (u⁻¹,z,E))
  simp only [r]
  field_simp [hu,hz] <;> ring

theorem stopInfinityReconstruct_torus (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (hv : 1+u⁻¹^2 ≠ 0) :
    stopInfinityReconstruct f (u⁻¹,z,r u*(z+z⁻¹)) = levelState f u z := by
  have hu2 : 1+u^2 ≠ 0 := by
    intro h
    apply hv
    field_simp [hu]
    linear_combination h
  have h4 : u⁻¹*z/(1+u⁻¹^2) ≠ 0 := div_ne_zero (mul_ne_zero (inv_ne_zero hu) hz) hv
  have h5 : u⁻¹/((1+u⁻¹^2)*z) ≠ 0 := div_ne_zero (inv_ne_zero hu) (mul_ne_zero hv hz)
  ext i
  fin_cases i
  · change sphereInv ((u⁻¹:ℂ) : OnePoint ℂ) = (u : OnePoint ℂ)
    rw [sphereInv_coe u⁻¹ (inv_ne_zero hu),inv_inv]
  · rfl
  · change ((r u*(z+z⁻¹)*z/(1+u⁻¹^2):ℂ) : OnePoint ℂ) =
      ((u*(z^2+1):ℂ) : OnePoint ℂ)
    congr 1
    simp only [r]
    field_simp [hu,hz,hv,hu2] <;> ring_nf <;> field_simp [hu2] <;> ring
  · change ((u⁻¹*(z^2+(reciprocityPhase f)^2):ℂ) : OnePoint ℂ) =
      (((z^2+(reciprocityPhase f)^2)/u:ℂ) : OnePoint ℂ)
    congr 1
    ring
  · change sphereInv ((u⁻¹*z/(1+u⁻¹^2):ℂ) : OnePoint ℂ) = ((r u/z:ℂ) : OnePoint ℂ)
    rw [sphereInv_coe _ h4]
    congr 1
    simp only [r]
    field_simp [hu,hz,hv,hu2] <;> ring
  · change sphereInv ((u⁻¹/((1+u⁻¹^2)*z):ℂ) : OnePoint ℂ) = ((r u*z:ℂ) : OnePoint ℂ)
    rw [sphereInv_coe _ h5]
    congr 1
    simp only [r]
    field_simp [hu,hz,hv,hu2] <;> ring

theorem stopInfinity_reconstruction_on_level (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val ∈ stopInfinitySource) : stopInfinityReconstruct f (stopInfinityCoord p.val) = p.val := by
  apply Eq.symm
  apply reconstruction_on_closure
    (range (fun a : TorusLevel f x => levelState f a.val.1 a.val.2))
    stopInfinitySource stopInfinitySource_open stopInfinityCoord
    (stopInfinityReconstruct f) id
    (heq := ?_) (p := p.val) p.property hp (stopInfinityCoord_continuousAt p.val hp)
    (stopInfinityReconstruct_continuousOn f |>.continuousAt
      (stopAmbientDomain_open.mem_nhds (stopInfinityCoord_mem p.val hp))) continuousAt_id
  intro q hq hqU
  obtain ⟨a,rfl⟩ := hq
  rw [stopInfinityCoord_levelState f a.val.1 a.val.2 a.property.1 a.property.2.1]
  have hv : 1+(a.val.1)⁻¹^2 ≠ 0 := by
    simpa only [levelState,Matrix.cons_val_zero,sphereInv_coe _ a.property.1,sphereValue_coe] using hqU.2.2.2.2
  exact (stopInfinityReconstruct_torus f a.val.1 a.val.2 a.property.1 a.property.2.1 hv).symm

theorem stopConstraint_analytic (p : StopAmbient) (hp : p ∈ stopAmbientDomain) :
    AnalyticAt ℂ stopConstraint p := by
  have hv : AnalyticAt ℂ (fun p : StopAmbient => p.1) p := analyticAt_fst
  have hz : AnalyticAt ℂ (fun p : StopAmbient => p.2.1) p := analyticAt_fst.comp analyticAt_snd
  have hE : AnalyticAt ℂ (fun p : StopAmbient => p.2.2) p := analyticAt_snd.comp analyticAt_snd
  exact ((hv.mul hE).div (analyticAt_const.add (hv.pow 2)) hp.2).sub (hz.add (hz.inv hp.1))

theorem stopInfinity_constraint_on_level (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val ∈ stopInfinitySource) : stopConstraint (stopInfinityCoord p.val) = 0 := by
  apply Eq.symm
  apply reconstruction_on_closure
    (range (fun a : TorusLevel f x => levelState f a.val.1 a.val.2))
    stopInfinitySource stopInfinitySource_open stopInfinityCoord stopConstraint (fun _ => (0:ℂ))
    (heq := ?_) (p := p.val) p.property hp (stopInfinityCoord_continuousAt p.val hp)
    ((stopConstraint_analytic _ (stopInfinityCoord_mem p.val hp)).continuousAt) continuousAt_const
  intro q hq hqU
  obtain ⟨a,rfl⟩ := hq
  rw [stopInfinityCoord_levelState f a.val.1 a.val.2 a.property.1 a.property.2.1]
  have hv : 1+(a.val.1)⁻¹^2 ≠ 0 := by
    have hh := hqU.2.2.2.2
    change 1+(sphereValue (sphereInv (a.val.1 : OnePoint ℂ)))^2 ≠ 0 at hh
    simpa only [sphereInv_coe _ a.property.1,sphereValue_coe] using hh
  have hu2 : 1+a.val.1^2 ≠ 0 := by
    intro h
    apply hv
    field_simp [a.property.1]
    linear_combination h
  dsimp only [stopConstraint,r]
  field_simp [a.property.1,a.property.2.1,hv,hu2] <;> ring_nf <;> field_simp [hu2] <;> ring

theorem stopInfinity_trace_on_level (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val ∈ stopInfinitySource) :
    StopProofs.resolvedTrace f (stopInfinityCoord p.val) = (4*x:ℂ) := by
  apply Eq.symm
  apply reconstruction_on_closure
    (range (fun a : TorusLevel f x => levelState f a.val.1 a.val.2))
    stopInfinitySource stopInfinitySource_open stopInfinityCoord (StopProofs.resolvedTrace f)
    (fun _ => (4*x:ℂ)) (heq := ?_) (p := p.val) p.property hp
    (stopInfinityCoord_continuousAt p.val hp)
    ((StopProofs.resolvedTrace_analytic f _).continuousAt) continuousAt_const
  intro q hq hqU
  obtain ⟨a,rfl⟩ := hq
  rw [stopInfinityCoord_levelState f a.val.1 a.val.2 a.property.1 a.property.2.1,
    ← StopProofs.D_resolvedTrace f a.val.1 a.val.2 a.property.1 a.property.2.1]
  exact a.property.2.2.symm

theorem stopInfinity_embedding (f : Flux) (x : ℝ) :
    Topology.IsEmbedding (fun p : {p : ResolvedLevel f x | p.val ∈ stopInfinitySource} =>
      stopInfinityCoord p.val.val) := by
  have hc : Continuous (fun p : {p : ResolvedLevel f x | p.val ∈ stopInfinitySource} =>
      stopInfinityCoord p.val.val) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hi : Continuous (fun q : {p : ResolvedLevel f x | p.val ∈ stopInfinitySource} => q.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (stopInfinityCoord_continuousAt p.val.val p.property).comp_of_eq hi.continuousAt rfl
  exact embedding_of_reconstruction_on
    (fun p : {p : ResolvedLevel f x | p.val ∈ stopInfinitySource} => p.val.val)
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
    (fun p => stopInfinityCoord p.val.val) (stopInfinityReconstruct f) stopAmbientDomain hc
    (fun p => stopInfinityCoord_mem p.val.val p.property)
    (stopInfinityReconstruct_continuousOn f)
    (fun p => stopInfinity_reconstruction_on_level f x p.val p.property)

end HarperSquare.ProveFlow
