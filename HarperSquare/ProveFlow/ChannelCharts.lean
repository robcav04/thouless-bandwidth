import HarperSquare.ProveFlow.TorusCharts
import HarperSquare.ProveFlow.StopZeroCharts
import HarperSquare.ProveFlow.FiniteFibers

/-! Proposition 7.2, Steps 2–3: the two channel coordinates, with the
holomorphic area-form Hamiltonians and their finite boundary fibres. -/
noncomputable section
open Set Filter Metric Polynomial Matrix
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

def channelSlot (c : Bool) : Fin 6 := if c then 4 else 5
def channelCoord (c : Bool) (p : ResolvedState) : ℂ × ℂ :=
  (sphereValue (p 0),sphereValue (p (channelSlot c)))

def channelAmbient (f : Flux) (c : Bool) : Set (ℂ × ℂ) := {p |
  p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (if c then True else
    p.2^2+r p.1^2 ≠ 0 ∧ p.2^2+(reciprocityPhase f)^2*r p.1^2 ≠ 0)}

def channelSource (f : Flux) (c : Bool) : Set ResolvedState := {p |
  p 0 ≠ ∞ ∧ p (channelSlot c) ≠ ∞ ∧ channelCoord c p ∈ channelAmbient f c}

def channelReconstruct (f : Flux) (c : Bool) (p : ℂ × ℂ) : ResolvedState :=
  let u := p.1
  let v := p.2
  let R := r u
  let δ := reciprocityPhase f
  if c then ![(u : OnePoint ℂ),((R/v:ℂ) : OnePoint ℂ),
    ((u*((R/v)^2+1):ℂ) : OnePoint ℂ),((((R/v)^2+δ^2)/u:ℂ) : OnePoint ℂ),
    (v : OnePoint ℂ),((R^2/v:ℂ) : OnePoint ℂ)]
  else ![(u : OnePoint ℂ),sphereInv ((R/v:ℂ) : OnePoint ℂ),
    sphereInv ((R^2/(u*(v^2+R^2)):ℂ) : OnePoint ℂ),
    sphereInv ((u*R^2/(v^2+δ^2*R^2):ℂ) : OnePoint ℂ),
    ((R^2/v:ℂ) : OnePoint ℂ),(v : OnePoint ℂ)]

def channelVelocity (f : Flux) (c : Bool) : (ℂ × ℂ) → ℂ × ℂ :=
  hamiltonianField (if c then -Complex.I/(4*f.q) else Complex.I/(4*f.q)) (channelHamiltonian f c)

theorem channelAmbient_open (f : Flux) (c : Bool) : IsOpen (channelAmbient f c) := by
  cases c
  · apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hu : ContinuousAt (fun p : ℂ × ℂ => p.1) p := continuousAt_fst
    have hv : ContinuousAt (fun p : ℂ × ℂ => p.2) p := continuousAt_snd
    have hr : ContinuousAt (fun p : ℂ × ℂ => r p.1) p := hu.add (hu.inv₀ hp.1)
    have h1 := ((hv.pow 2).add (hr.pow 2)).eventually_ne hp.2.2.1
    have h2 := ((hv.pow 2).add ((continuousAt_const.mul (hr.pow 2)))).eventually_ne hp.2.2.2
    filter_upwards [hu.eventually_ne hp.1,hv.eventually_ne hp.2.1,h1,h2] with q hu hv h1 h2
    exact ⟨hu,hv,h1,h2⟩
  · simpa only [channelAmbient,torusAmbient,ite_true,and_true] using torusAmbient_open

theorem channelAmbient_boundary (f : Flux) (c : Bool) (u v : ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hr : r u = 0) : (u,v) ∈ channelAmbient f c := by
  cases c
  · change u ≠ 0 ∧ v ≠ 0 ∧ v^2+r u^2 ≠ 0 ∧ v^2+(reciprocityPhase f)^2*r u^2 ≠ 0
    rw [hr]
    simp only [zero_pow (by norm_num : 2 ≠ 0),add_zero,mul_zero]
    exact ⟨hu,hv,pow_ne_zero 2 hv,pow_ne_zero 2 hv⟩
  · exact ⟨hu,hv,trivial⟩

theorem channelCoord_continuousAt (f : Flux) (c : Bool) (p : ResolvedState) (hp : p ∈ channelSource f c) :
    ContinuousAt (channelCoord c) p := by
  have h0 : Continuous (fun q : ResolvedState => q 0) := continuous_apply 0
  have h1 : Continuous (fun q : ResolvedState => q (channelSlot c)) := continuous_apply _
  exact ((sphereValue_continuousAt _ hp.1).comp_of_eq h0.continuousAt rfl).prodMk
    ((sphereValue_continuousAt _ hp.2.1).comp_of_eq h1.continuousAt rfl)

theorem channelSource_open (f : Flux) (c : Bool) : IsOpen (channelSource f c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h0 : Continuous (fun q : ResolvedState => q 0) := continuous_apply 0
  have h1 : Continuous (fun q : ResolvedState => q (channelSlot c)) := continuous_apply _
  have hc := (channelCoord_continuousAt f c p hp).tendsto.eventually
    ((channelAmbient_open f c).mem_nhds hp.2.2)
  filter_upwards [h0.continuousAt.eventually_ne hp.1,h1.continuousAt.eventually_ne hp.2.1,hc]
    with q hq0 hq1 hqc
  exact ⟨hq0,hq1,hqc⟩

theorem channelCoord_mem (f : Flux) (c : Bool) (p : ResolvedState) (hp : p ∈ channelSource f c) :
    channelCoord c p ∈ channelAmbient f c := hp.2.2

theorem channelCoord_reconstruct (f : Flux) (c : Bool) (p : ℂ × ℂ) :
    channelCoord c (channelReconstruct f c p) = p := by cases c <;> rfl

theorem channelReconstruct_source (f : Flux) (c : Bool) (p : ℂ × ℂ) (hp : p ∈ channelAmbient f c) :
    channelReconstruct f c p ∈ channelSource f c := by
  cases c <;> exact ⟨OnePoint.coe_ne_infty p.1,OnePoint.coe_ne_infty p.2,hp⟩

theorem channelVelocity_analytic (f : Flux) (c : Bool) (p : ℂ × ℂ) (hp : p ∈ channelAmbient f c) :
    AnalyticAt ℂ (channelVelocity f c) p :=
  hamiltonianField_analytic _ _ p (channelHamiltonian_analytic f c p hp.1 hp.2.1)

def channelBoundaryPolynomial (f : Flux) (c : Bool) (u : ℂ) : Polynomial ℂ :=
  (polyOrdered (polyChannelRow (fun j => u+omega f^j/u) (fun j => u+(omega f^j)⁻¹/u) c) f.q).trace

theorem channelBoundaryPolynomial_monic (f : Flux) (c : Bool) (u : ℂ) :
    (channelBoundaryPolynomial f c u).Monic ∧ (channelBoundaryPolynomial f c u).natDegree = f.q :=
  polyChannel_monic _ _ c f.q f.q_pos

theorem channelHamiltonian_boundary_eval (f : Flux) (c : Bool) (u v : ℂ) (hr : r u = 0) :
    channelHamiltonian f c (u,v) = (channelBoundaryPolynomial f c u).eval v := by
  let A := polyChannelRow (fun j => u+omega f^j/u) (fun j => u+(omega f^j)⁻¹/u) c
  have hrows (j : ℕ) : scalarChannel c (u+omega f^j/u) (u+(omega f^j)⁻¹/u) v (r u^2/v) =
      (A j).map (Polynomial.evalRingHom v) := by
    cases c <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      simp [A,polyChannelRow,scalarChannel,hr]
  rw [channelHamiltonian,funext hrows,← polyOrdered_eval]
  simp only [channelBoundaryPolynomial,A,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,
    Polynomial.eval_add,Matrix.map_apply,Polynomial.coe_evalRingHom]

theorem channel_boundary_finite_fiber (f : Flux) (c : Bool) (u C₀ : ℂ) (hr : r u = 0) :
    {v : ℂ | channelHamiltonian f c (u,v) = C₀}.Finite := by
  let Q : Polynomial ℂ := channelBoundaryPolynomial f c u-C C₀
  have hmon := channelBoundaryPolynomial_monic f c u
  have hc : (channelBoundaryPolynomial f c u).coeff f.q = 1 := by
    rw [← hmon.2]
    exact hmon.1.leadingCoeff
  have hQcoeff : Q.coeff f.q = 1 := by
    simp only [Q,Polynomial.coeff_sub,Polynomial.coeff_C,ite_eq_right f.q_pos.ne',hc,sub_zero]
  have hQ : Q ≠ 0 := by
    intro h
    have hh := hQcoeff
    rw [h,Polynomial.coeff_zero] at hh
    exact zero_ne_one hh
  apply (Polynomial.finite_setOfPred_isRoot hQ).subset
  intro v hv
  change Q.IsRoot v
  simp only [Polynomial.IsRoot.def,Q,Polynomial.eval_sub,Polynomial.eval_C]
  rw [← channelHamiltonian_boundary_eval f c u v hr,hv,sub_self]

theorem analytic_finite_germ_locally_constant (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0)
    (S : Set ℂ) (hS : S.Finite) (hmem : ∀ᶠ t in 𝓝 (0:ℂ), h t ∈ S) :
    h =ᶠ[𝓝 (0:ℂ)] (fun _ => h 0) := by
  obtain ⟨b,hb⟩ := meromorphic_finite_germ_constant h hh.meromorphicAt S hS
    (hmem.filter_mono nhdsWithin_le_nhds)
  have hlim := hh.continuousAt.continuousWithinAt (s := {(0:ℂ)}ᶜ) |>.tendsto
  have hlimb : Tendsto h (𝓝[≠] (0:ℂ)) (𝓝 b) := tendsto_const_nhds.congr' hb.symm
  have h0 : h 0 = b := tendsto_nhds_unique hlim hlimb
  rw [← h0] at hb
  exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE hb rfl

theorem channelReconstruct_continuousOn (f : Flux) (c : Bool) :
    ContinuousOn (channelReconstruct f c) (channelAmbient f c) := by
  have hu : ContinuousOn (fun p : ℂ × ℂ => p.1) (channelAmbient f c) := continuous_fst.continuousOn
  have hv : ContinuousOn (fun p : ℂ × ℂ => p.2) (channelAmbient f c) := continuous_snd.continuousOn
  have hr : ContinuousOn (fun p : ℂ × ℂ => r p.1) (channelAmbient f c) :=
    hu.add (hu.inv₀ (fun p hp => hp.1))
  have hZ : ContinuousOn (fun p : ℂ × ℂ => r p.1/p.2) (channelAmbient f c) :=
    hr.div hv (fun p hp => hp.2.1)
  have hs : Continuous ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe.continuous
  cases c
  · apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact hs.continuousOn.comp hu (fun _ _ => mem_univ _)
    · exact sphereInv_continuous.continuousOn.comp
        (hs.continuousOn.comp hZ (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
    · exact sphereInv_continuous.continuousOn.comp
        (hs.continuousOn.comp ((hr.pow 2).div (hu.mul ((hv.pow 2).add (hr.pow 2)))
          (fun p hp => mul_ne_zero hp.1 hp.2.2.1)) (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
    · exact sphereInv_continuous.continuousOn.comp
        (hs.continuousOn.comp ((hu.mul (hr.pow 2)).div
          ((hv.pow 2).add (continuousOn_const.mul (hr.pow 2))) (fun p hp => hp.2.2.2))
          (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
    · exact hs.continuousOn.comp ((hr.pow 2).div hv (fun p hp => hp.2.1)) (fun _ _ => mem_univ _)
    · exact hs.continuousOn.comp hv (fun _ _ => mem_univ _)
  · apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact hs.continuousOn.comp hu (fun _ _ => mem_univ _)
    · exact hs.continuousOn.comp hZ (fun _ _ => mem_univ _)
    · exact hs.continuousOn.comp (hu.mul ((hZ.pow 2).add continuousOn_const)) (fun _ _ => mem_univ _)
    · exact hs.continuousOn.comp (((hZ.pow 2).add continuousOn_const).div hu (fun p hp => hp.1))
        (fun _ _ => mem_univ _)
    · exact hs.continuousOn.comp hv (fun _ _ => mem_univ _)
    · exact hs.continuousOn.comp ((hr.pow 2).div hv (fun p hp => hp.2.1)) (fun _ _ => mem_univ _)

def torusChannelCoord (c : Bool) (u z : ℂ) : ℂ × ℂ := (u,if c then r u/z else r u*z)

theorem channelCoord_levelState (f : Flux) (c : Bool) (u z : ℂ) :
    channelCoord c (levelState f u z) = torusChannelCoord c u z := by cases c <;> rfl

theorem channelHamiltonian_torus (f : Flux) (c : Bool) (u z : ℂ) (hz : z ≠ 0) (hr : r u ≠ 0) :
    channelHamiltonian f c (torusChannelCoord c u z) = D f u z := by
  have hu : u ≠ 0 := by
    intro h
    apply hr
    simp only [h,r,_root_.inv_zero,add_zero]
  have hrows (j : ℕ) : scalarChannel c (u+omega f^j/u) (u+(omega f^j)⁻¹/u)
      (if c then r u/z else r u*z) (r u^2/(if c then r u/z else r u*z)) = Frow f u z (-1) j := by
    cases c <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      simp [scalarChannel,Frow,rowOver,r,div_eq_mul_inv] <;> field_simp [hu,hz,hr] <;> ring
  change (ordered (fun j => scalarChannel c (u+omega f^j/u) (u+(omega f^j)⁻¹/u)
    (if c then r u/z else r u*z) (r u^2/(if c then r u/z else r u*z))) f.q).trace = D f u z
  rw [funext hrows]
  rfl

theorem channelReconstruct_torus (f : Flux) (c : Bool) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (hr : r u ≠ 0) (hA : torusChannelCoord c u z ∈ channelAmbient f c) :
    channelReconstruct f c (torusChannelCoord c u z) = levelState f u z := by
  cases c
  · have h1 : r u/(r u*z) ≠ 0 := div_ne_zero hr (mul_ne_zero hr hz)
    have h2 : r u^2/(u*((r u*z)^2+r u^2)) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ hr) (mul_ne_zero hu hA.2.2.1)
    have h3 : u*r u^2/((r u*z)^2+(reciprocityPhase f)^2*r u^2) ≠ 0 :=
      div_ne_zero (mul_ne_zero hu (pow_ne_zero _ hr)) hA.2.2.2
    have hz2 : z^2+1 ≠ 0 := by
      intro h
      apply hA.2.2.1
      change (r u*z)^2+r u^2 = 0
      linear_combination (r u)^2*h
    have hz3 : z^2+(reciprocityPhase f)^2 ≠ 0 := by
      intro h
      apply hA.2.2.2
      change (r u*z)^2+(reciprocityPhase f)^2*r u^2 = 0
      linear_combination (r u)^2*h
    ext i
    fin_cases i
    · rfl
    · change sphereInv ((r u/(r u*z):ℂ) : OnePoint ℂ) = (z : OnePoint ℂ)
      rw [sphereInv_coe _ h1]
      congr 1
      field_simp [hz,hr] <;> ring
    · change sphereInv ((r u^2/(u*((r u*z)^2+r u^2)):ℂ) : OnePoint ℂ) =
        ((u*(z^2+1):ℂ) : OnePoint ℂ)
      rw [sphereInv_coe _ h2]
      congr 1
      field_simp [hu,hz,hr,hA.2.2.1,hz2] <;> ring_nf <;>
        (try field_simp [hu,hz,hr,hz2]) <;> ring
    · change sphereInv ((u*r u^2/((r u*z)^2+(reciprocityPhase f)^2*r u^2):ℂ) : OnePoint ℂ) =
        (((z^2+(reciprocityPhase f)^2)/u:ℂ) : OnePoint ℂ)
      rw [sphereInv_coe _ h3]
      congr 1
      field_simp [hu,hz,hr,hA.2.2.2,hz3] <;> ring_nf <;>
        (try field_simp [hu,hz,hr,hz3]) <;> ring
    · change ((r u^2/(r u*z):ℂ) : OnePoint ℂ) = ((r u/z:ℂ) : OnePoint ℂ)
      congr 1
      field_simp [hz,hr] <;> ring
    · rfl
  · have hswap : r u/(r u/z) = z := by field_simp [hz,hr]
    ext i
    fin_cases i
    · rfl
    · change ((r u/(r u/z):ℂ) : OnePoint ℂ) = (z : OnePoint ℂ)
      rw [hswap]
    · change ((u*((r u/(r u/z))^2+1):ℂ) : OnePoint ℂ) = _
      rw [hswap]
      rfl
    · change ((((r u/(r u/z))^2+(reciprocityPhase f)^2)/u:ℂ) : OnePoint ℂ) = _
      rw [hswap]
      rfl
    · rfl
    · change ((r u^2/(r u/z):ℂ) : OnePoint ℂ) = ((r u*z:ℂ) : OnePoint ℂ)
      congr 1
      field_simp [hz,hr] <;> ring

theorem channel_reconstruction_on_level (f : Flux) (x : ℝ) (c : Bool) (p : ResolvedLevel f x)
    (hp : p.val ∈ channelSource f c) : channelReconstruct f c (channelCoord c p.val) = p.val := by
  apply Eq.symm
  apply reconstruction_on_closure
    (range (fun a : TorusLevel f x => levelState f a.val.1 a.val.2))
    (channelSource f c) (channelSource_open f c) (channelCoord c) (channelReconstruct f c) id
    (heq := ?_) (p := p.val) p.property hp (channelCoord_continuousAt f c p.val hp)
    (channelReconstruct_continuousOn f c |>.continuousAt
      ((channelAmbient_open f c).mem_nhds (channelCoord_mem f c p.val hp))) continuousAt_id
  intro q hq hqU
  obtain ⟨a,rfl⟩ := hq
  rw [channelCoord_levelState]
  have hA : torusChannelCoord c a.val.1 a.val.2 ∈ channelAmbient f c := by
    rw [← channelCoord_levelState f c a.val.1 a.val.2]
    exact hqU.2.2
  have hr : r a.val.1 ≠ 0 := by
    intro h
    have hv := hA.2.1
    cases c <;> simp [torusChannelCoord,h] at hv
  exact (channelReconstruct_torus f c a.val.1 a.val.2 a.property.1 a.property.2.1 hr hA).symm

theorem channel_trace_on_level (f : Flux) (x : ℝ) (c : Bool) (p : ResolvedLevel f x)
    (hp : p.val ∈ channelSource f c) : channelHamiltonian f c (channelCoord c p.val) = (4*x:ℂ) := by
  apply Eq.symm
  apply reconstruction_on_closure
    (range (fun a : TorusLevel f x => levelState f a.val.1 a.val.2))
    (channelSource f c) (channelSource_open f c) (channelCoord c) (channelHamiltonian f c)
    (fun _ => (4*x:ℂ)) (heq := ?_) (p := p.val) p.property hp
    (channelCoord_continuousAt f c p.val hp)
    ((channelHamiltonian_analytic f c _ (channelCoord_mem f c p.val hp).1
      (channelCoord_mem f c p.val hp).2.1).continuousAt) continuousAt_const
  intro q hq hqU
  obtain ⟨a,rfl⟩ := hq
  rw [channelCoord_levelState]
  have hA : torusChannelCoord c a.val.1 a.val.2 ∈ channelAmbient f c := by
    rw [← channelCoord_levelState f c a.val.1 a.val.2]
    exact hqU.2.2
  have hr : r a.val.1 ≠ 0 := by
    intro h
    have hv := hA.2.1
    cases c <;> simp [torusChannelCoord,h] at hv
  rw [channelHamiltonian_torus f c a.val.1 a.val.2 a.property.2.1 hr]
  exact a.property.2.2.symm

theorem channel_embedding (f : Flux) (x : ℝ) (c : Bool) : Topology.IsEmbedding
    (fun p : {p : ResolvedLevel f x | p.val ∈ channelSource f c} => channelCoord c p.val.val) := by
  have hc : Continuous (fun p : {p : ResolvedLevel f x | p.val ∈ channelSource f c} => channelCoord c p.val.val) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hi : Continuous (fun q : {p : ResolvedLevel f x | p.val ∈ channelSource f c} => q.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (channelCoord_continuousAt f c p.val.val p.property).comp_of_eq hi.continuousAt rfl
  exact embedding_of_reconstruction_on
    (fun p : {p : ResolvedLevel f x | p.val ∈ channelSource f c} => p.val.val)
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
    (fun p => channelCoord c p.val.val) (channelReconstruct f c) (channelAmbient f c) hc
    (fun p => channelCoord_mem f c p.val.val p.property) (channelReconstruct_continuousOn f c)
    (fun p => channel_reconstruction_on_level f x c p.val p.property)

end HarperSquare.ProveFlow
