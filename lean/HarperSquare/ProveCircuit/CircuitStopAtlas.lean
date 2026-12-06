import HarperSquare.ProveCircuit.CircuitFamily

/-! The stopped charts of Proposition 3.1 resolve each q-fold cluster into
branches with distinct energy slopes, as used in Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter Set
namespace HarperSquare.ProveCircuit

/-- A complete simple running enumeration matches a complete stopped atlas
bijectively. Analytic choice prevents a branch from changing its energy germ. -/
lemma stopped_atlas_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Flux) (t a : ℝ) (z : ι → ℝ → ℂ) (Z : κ → ℝ → ℂ)
    (hz : ∀ i, AnalyticAt ℝ (z i) a) (hZ : ∀ j, AnalyticAt ℝ (Z j) a)
    (hr : ∀ i k, (tiedTick f k t).charpoly.eval (z i k) = 0)
    (hi : ∀ k, Real.sin k ≠ 0 → Function.Injective (fun i => z i k))
    (henum : ∀ᶠ k in 𝓝[≠] a, ∀ ζ ∈ tickRoots f k t, ∃ j, ζ = Z j k)
    (hcard : Fintype.card ι = Fintype.card κ) :
    ∃ e : ι ≃ κ, ∀ i, z i =ᶠ[𝓝 a] Z (e i) := by
  classical
  have hmatch (i : ι) : ∃ j, z i =ᶠ[𝓝 a] Z j := by
    apply StopProofs.finite_analytic_choice (z i) Z a (hz i) hZ
    filter_upwards [henum] with k hk
    apply hk
    simpa only [tickRoots, Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot] using hr i k
  let e : ι → κ := fun i => Classical.choose (hmatch i)
  have he (i : ι) : z i =ᶠ[𝓝 a] Z (e i) := Classical.choose_spec (hmatch i)
  have hinj : Function.Injective e := by
    intro i j hij
    have hg : z i =ᶠ[𝓝 a] z j := (he i).trans (hij ▸ (he j).symm)
    obtain ⟨k,hk,hrun⟩ := (hg.filter_mono nhdsWithin_le_nhds |>.and (StopProofs.running_punctured a)).exists
    exact hi k hrun hk
  exact ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,hcard⟩),he⟩

/-- The energy-labelled atlas at the zero stop, including the bijective germ
matching needed for the first stopped ordering reversal in Proposition 7.1. -/
lemma signed_zero_atlas (f : Flux) (t : ℝ) (ht : |t| < 4) (C : SignedBranches f t) :
    ∃ e : (Bool × Fin f.q) ≃ (Bool × {E : ℝ // E ∈ levelRoots f (t/4)}),
      ∀ i, C.z i 0 = StopProofs.stopSign (e i).1 ∧
        HasDerivAt (C.z i) (((e i).2.val : ℂ)/4) 0 := by
  classical
  obtain ⟨L,hD,hline,henum⟩ := prop7_zero_chart_family f t ht
  have ha : AnalyticAt ℝ (fun k : ℝ => (k,t)) 0 := analyticAt_id.prod analyticAt_const
  have hx : t/4 ∈ band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  obtain ⟨e,he⟩ := stopped_atlas_equiv f t 0 C.z (fun j k => (L j).z (k,t))
    (fun i => C.analytic_z i 0) (fun j => (L j).analytic_z.comp_of_eq ha rfl)
    C.root C.distinct (henum.mono (fun k hk ζ hζ => (hk ζ).mp hζ))
    (by simp [Fintype.card_prod, (prop1_simple_roots f (t/4) hx).1])
  refine ⟨e,fun i => ⟨?_,?_⟩⟩
  · exact (he i).self_of_nhds.trans (hline (e i) t)
  · exact (hD (e i)).congr_of_eventuallyEq (he i)

/-- Reciprocity transports both the complete zero-stop atlas and its energy
derivatives to the far stop. This is the reciprocity step cited in the second
paragraph of the proof of Proposition 7.1. -/
lemma pi_atlas_derivatives (f : Flux) (t : ℝ) (ht : |t| < 4) :
    ∃ R : (i : Bool × {E : ℝ // E ∈ levelRoots f ((-t)/4)}) →
      StopProofs.LocalClockChart f Real.pi t (reciprocityPhase f / StopProofs.stopSign i.1)
        (StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1)),
      (∀ i, HasDerivAt (fun k => (R i).z (k,t))
        (-reciprocityPhase f * (i.2.val : ℂ)/4) Real.pi) ∧
      ∀ᶠ k in 𝓝[≠] Real.pi, ∀ ζ : ℂ, ζ ∈ tickRoots f k t ↔ ∃ i, ζ = (R i).z (k,t) := by
  classical
  obtain ⟨L,hD,hline,henum⟩ := prop7_zero_chart_family f (-t) (by simpa using ht)
  let E := {E : ℝ // E ∈ levelRoots f ((-t)/4)}
  let I := Bool × E
  letI : Fintype E := (inferInstance : Fintype ↥(levelRoots f ((-t)/4)))
  letI : Fintype I := inferInstanceAs (Fintype (Bool × E))
  have hR (i : I) := prop7_pi_clock_chart f t ht (StopProofs.stopSign i.1)
    (StopProofs.stopSign_cases i.1) (StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1)) (L i)
  let R := fun i => Classical.choose (hR i)
  have hRz (i : I) := (Classical.choose_spec (hR i)).1
  have hder (i : I) : HasDerivAt (fun k => (R i).z (k,t))
      (-reciprocityPhase f * (i.2.val : ℂ)/4) Real.pi := by
    have hl : HasDerivAt (fun k => (L i).z (Real.pi-k,-t)) (-(i.2.val : ℂ)/4) Real.pi := by
      simpa [Function.comp_def,neg_div] using (hD i).scomp_of_eq Real.pi
        ((hasDerivAt_id Real.pi).const_sub Real.pi) (by simp)
    have hn : (L i).z (Real.pi-Real.pi,-t) ≠ 0 := by
      rw [sub_self,hline]
      rcases StopProofs.stopSign_cases i.1 with h | h <;> rw [h] <;> simp
    have hd := (hasDerivAt_const Real.pi (reciprocityPhase f)).div hl hn
    have hv : (0 * (L i).z (Real.pi-Real.pi,-t) - reciprocityPhase f * (-(i.2.val : ℂ)/4)) /
        (L i).z (Real.pi-Real.pi,-t)^2 = -reciprocityPhase f*(i.2.val : ℂ)/4 := by
      rw [sub_self,hline]
      rcases StopProofs.stopSign_cases i.1 with h | h <;> rw [h] <;> simp <;> ring
    rw [hv] at hd
    convert hd using 1
    funext k
    exact hRz i (k,t)
  have hRoots : ∀ᶠ k in 𝓝 Real.pi, ∀ i : I,
      (tiedTick f k t).charpoly.eval ((R i).z (k,t)) = 0 := by
    apply eventually_all.mpr
    intro i
    exact (continuousAt_id.prodMk continuousAt_const).tendsto.eventually (R i).root
  have hm : Tendsto (fun k : ℝ => Real.pi-k) (𝓝[≠] Real.pi) (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : ContinuousAt (fun k : ℝ => Real.pi-k) Real.pi := continuousAt_const.sub continuousAt_id
      simpa only [sub_self] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {Real.pi}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with k hk
      change Real.pi-k ≠ 0
      have hn : k ≠ Real.pi := by simpa using hk
      intro h; apply hn; linarith
  refine ⟨R,hder,?_⟩
  filter_upwards [hm.eventually henum,hRoots.filter_mono nhdsWithin_le_nhds,
    StopProofs.running_punctured Real.pi] with k henum hroots hk
  intro ζ
  constructor
  · intro hζ
    have hzroot : (tiedTick f k t).charpoly.eval ζ = 0 := by
      simpa only [tickRoots,Multiset.mem_toFinset,
        Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hζ
    have hz0 : ζ ≠ 0 := by
      intro h
      simpa [h] using ((prop6a_simple f k t hk ht).2 ζ hζ).1
    have hδ : reciprocityPhase f ≠ 0 := Complex.exp_ne_zero _
    have hf := prop7_tick_root_flip f k t hk ht ζ hzroot
    have hmζ : reciprocityPhase f/ζ ∈ tickRoots f (Real.pi-k) (-t) := by
      simpa only [tickRoots,Multiset.mem_toFinset,
        Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hf
    obtain ⟨i,hi⟩ := (henum _).mp hmζ
    refine ⟨i,?_⟩
    rw [hRz,← hi]
    field_simp
  · rintro ⟨i,rfl⟩
    simpa only [tickRoots,Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hroots i

lemma signed_pi_atlas (f : Flux) (t : ℝ) (ht : |t| < 4) (C : SignedBranches f t) :
    ∃ e : (Bool × Fin f.q) ≃ (Bool × {E : ℝ // E ∈ levelRoots f ((-t)/4)}),
      ∀ i, C.z i Real.pi = reciprocityPhase f / StopProofs.stopSign (e i).1 ∧
        HasDerivAt (C.z i) (-reciprocityPhase f*((e i).2.val : ℂ)/4) Real.pi := by
  classical
  obtain ⟨R,hD,henum⟩ := pi_atlas_derivatives f t ht
  have ha : AnalyticAt ℝ (fun k : ℝ => (k,t)) Real.pi := analyticAt_id.prod analyticAt_const
  have hx : (-t)/4 ∈ band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  obtain ⟨e,he⟩ := stopped_atlas_equiv f t Real.pi C.z (fun j k => (R j).z (k,t))
    (fun i => C.analytic_z i Real.pi) (fun j => (R j).analytic_z.comp_of_eq ha rfl)
    C.root C.distinct (henum.mono (fun k hk ζ hζ => (hk ζ).mp hζ))
    (by simp [Fintype.card_prod, (prop1_simple_roots f ((-t)/4) hx).1])
  refine ⟨e,fun i => ⟨?_,?_⟩⟩
  · exact (he i).self_of_nhds.trans (R (e i)).initial_z
  · exact (hD (e i)).congr_of_eventuallyEq (he i)

end HarperSquare.ProveCircuit
