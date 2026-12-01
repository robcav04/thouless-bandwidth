import HarperSquare.ProveSite.Stops

/-! Section 5 reciprocity transports the increasing analytic families between
stops. Keep only their running-branch data here, so that the stopped labels
are conclusions of the argument rather than assumptions of the transport. -/
noncomputable section
open scoped Topology
open Filter Set Matrix Polynomial
namespace HarperSquare.ProveSite

structure RunningBranches (f : Flux) (t : ℝ) where
  z : Fin f.q → ℝ → ℂ
  speed : Fin f.q → ℝ → ℝ
  analytic_z : ∀ j k, AnalyticAt ℝ (z j) k
  analytic_speed : ∀ j k, AnalyticAt ℝ (speed j) k
  root : ∀ j k, (tiedTick f k t).charpoly.eval (z j k) = 0
  unit : ∀ j k, ‖z j k‖ = 1
  positive : ∀ j k, 0 < speed j k
  running_speed : ∀ j k, Real.sin k ≠ 0 → speed j k = elapsedSlope f k (z j k)
  distinct : ∀ k, Real.sin k ≠ 0 → Function.Injective (fun j => z j k)
  exhaustive : ∀ k, Real.sin k ≠ 0 → ∀ ζ ∈ tickRoots f k t,
    0 < elapsedSlope f k ζ ↔ ∃ j, ζ = z j k

def runningFamily {f : Flux} {t : ℝ} (C : IncreasingBranches f t) : RunningBranches f t where
  z := C.z
  speed := C.speed
  analytic_z := C.analytic_z
  analytic_speed := C.analytic_speed
  root := C.root
  unit := C.unit
  positive := C.positive
  running_speed := C.running_speed
  distinct := C.distinct
  exhaustive := C.exhaustive

theorem running_germ_injective {f : Flux} {t : ℝ}
    (C : RunningBranches f t) (a : ℝ) {i j : Fin f.q}
    (h : C.z i =ᶠ[𝓝 a] C.z j) : i = j := by
  obtain ⟨k,hz,hk⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (StopProofs.running_punctured a)).exists
  exact C.distinct k hk hz

theorem running_chart_matches {f : Flux} {t a : ℝ}
    (C : RunningBranches f t) {s : ℂ} {v : ℝ}
    (L : StopProofs.LocalClockChart f a t s v) (hv : 0 < v) :
    ∃ j : Fin f.q,
      (fun k => L.z (k,t)) =ᶠ[𝓝 a] C.z j ∧
      (fun k => L.speed (k,t)) =ᶠ[𝓝 a] C.speed j := by
  have hline : AnalyticAt ℝ (fun k : ℝ => (k,t)) a :=
    analyticAt_id.prod analyticAt_const
  have hz := L.analytic_z.comp_of_eq hline rfl
  have hs := L.analytic_speed.comp_of_eq hline rfl
  have hroot := hline.continuousAt.tendsto.eventually L.root
  have hrun := hline.continuousAt.tendsto.eventually L.running
  have hp : ∀ᶠ k in 𝓝 a, 0 < L.speed (k,t) := by
    have hp0 : 0 < L.speed (a,t) := by rw [L.initial_speed]; exact hv
    simpa only [Function.comp_def] using hs.continuousAt.eventually_const_lt hp0
  have hmem : ∀ᶠ k in 𝓝[≠] a, ∃ j, L.z (k,t) = C.z j k := by
    filter_upwards [hroot.filter_mono nhdsWithin_le_nhds,
      hrun.filter_mono nhdsWithin_le_nhds, hp.filter_mono nhdsWithin_le_nhds,
      StopProofs.running_punctured a] with k hr hrun hp hk
    have hm : L.z (k,t) ∈ tickRoots f k t := by
      simpa only [tickRoots, Multiset.mem_toFinset,
        Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot] using hr
    exact (C.exhaustive k hk _ hm).mp (by rw [← hrun hk]; exact hp)
  obtain ⟨j,hj⟩ := StopProofs.finite_analytic_choice _ C.z a hz (fun j => C.analytic_z j a) hmem
  refine ⟨j,hj,?_⟩
  exact StopProofs.clock_speed_germ f _ _ _ _ a hs.continuousAt
    (C.analytic_speed j a).continuousAt hj hrun
    (Eventually.of_forall (C.running_speed j))

theorem running_zero_slopes (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : RunningBranches f t) (E : ℝ) (hE : (P f).eval E = t) :
    ∃! j : Fin f.q, deriv (C.z j) 0 = (E:ℂ)/4 ∧
      C.speed j 0 = rootWeight f E ∧
      (deriv (C.z j) 0/(Complex.I*C.z j 0)).re =
        -realSign ((P f).derivative.eval E)*E/4 := by
  classical
  have hx : t/4 ∈ band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have hm : E ∈ levelRoots f (t/4) := (mem_levelRoots_iff f _ _).mpr (by rw [hE]; ring)
  have hd := ((prop1_simple_roots f (t/4) hx).2 E hm).2
  obtain ⟨L,hD,hline,henum⟩ := prop7_zero_chart_family f t ht
  obtain ⟨b,hb,hbu⟩ := prop7_positive_stop_copy f E hd
  let i₀ : Bool × {e : ℝ // e ∈ levelRoots f (t/4)} := (b,⟨E,hm⟩)
  obtain ⟨j,hz,hv⟩ := running_chart_matches C (L i₀) hb
  have hdj : deriv (C.z j) 0 = (E:ℂ)/4 :=
    hz.deriv_eq.symm.trans (hD i₀).deriv
  have hsj : C.speed j 0 = StopProofs.stopSpeed f E (StopProofs.stopSign b) :=
    hv.self_of_nhds.symm.trans (L i₀).initial_speed
  have hzj : C.z j 0 = StopProofs.stopSign b :=
    hz.self_of_nhds.symm.trans (L i₀).initial_z
  have hread := positive_stopped_readout f E b hd hb
  refine ⟨j,⟨hdj,hsj.trans hread.1,?_⟩,?_⟩
  · rw [hdj,hzj]
    exact hread.2
  · intro j' hj'
    have hmem : ∀ᶠ k in 𝓝[≠] (0:ℝ), ∃ i, C.z j' k = (L i).z (k,t) := by
      filter_upwards [henum] with k hk
      apply (hk _).mp
      simpa only [tickRoots, Multiset.mem_toFinset,
        Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot] using C.root j' k
    have hlin : AnalyticAt ℝ (fun k : ℝ => (k,t)) 0 := analyticAt_id.prod analyticAt_const
    obtain ⟨i,hi⟩ := StopProofs.finite_analytic_choice (C.z j')
      (fun i k => (L i).z (k,t)) 0 (C.analytic_z j' 0)
      (fun i => (L i).analytic_z.comp_of_eq hlin rfl) hmem
    have hs := StopProofs.clock_speed_germ f _ _ _ _ 0
      (C.analytic_speed j' 0).continuousAt
      ((L i).analytic_speed.comp_of_eq hlin rfl).continuousAt hi
      (Eventually.of_forall (C.running_speed j'))
      (hlin.continuousAt.tendsto.eventually (L i).running)
    have hp : 0 < StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1) := by
      have hs0 : C.speed j' 0 = (L i).speed (0,t) := hs.self_of_nhds
      rw [← (L i).initial_speed, ← hs0]
      exact C.positive j' 0
    have he : i.2.val = E := by
      have hc : ((i.2.val:ℂ)/4) = (E:ℂ)/4 :=
        (hD i).deriv.symm.trans (hi.deriv_eq.symm.trans hj'.1)
      exact_mod_cast (show (i.2.val:ℂ) = (E:ℂ) by linear_combination 4*hc)
    have hbi : i.1 = b := hbu i.1 (by simpa only [he] using hp)
    have hii : i = i₀ := Prod.ext hbi (Subtype.ext he)
    have hi' : C.z j' =ᶠ[𝓝 (0:ℝ)] fun k => (L i₀).z (k,t) := by
      filter_upwards [hi] with k hk
      exact hk.trans (congrArg (fun i => (L i).z (k,t)) hii)
    exact running_germ_injective C 0 (hi'.trans hz)


theorem pi_chart_family_derivative (f : Flux) (t : ℝ) (ht : |t|<4) :
    ∃ R : (i : Bool × {e : ℝ // e∈levelRoots f ((-t)/4)}) →
      StopProofs.LocalClockChart f Real.pi t (reciprocityPhase f/StopProofs.stopSign i.1)
        (StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1)),
      (∀ i, HasDerivAt (fun k => (R i).z (k,t))
        (-reciprocityPhase f*(i.2.val:ℂ)/4) Real.pi) ∧
      ∀ᶠ k in 𝓝[≠] Real.pi, ∀ ζ : ℂ, ζ∈tickRoots f k t ↔ ∃ i, ζ=(R i).z (k,t) := by
  classical
  obtain ⟨L,hD,hline,henum⟩ := prop7_zero_chart_family f (-t) (by simpa using ht)
  let E := {e : ℝ // e∈levelRoots f ((-t)/4)}
  let I := Bool × E
  letI : Fintype E := (inferInstance : Fintype ↑(levelRoots f ((-t)/4)))
  letI : Fintype I := inferInstanceAs (Fintype (Bool × E))
  let v : I → ℝ := fun i => StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1)
  have hR (i : I) : ∃ R : StopProofs.LocalClockChart f Real.pi t
      (reciprocityPhase f/StopProofs.stopSign i.1) (v i),
      (∀ kt : ℝ × ℝ, R.z kt=reciprocityPhase f/(L i).z (Real.pi-kt.1,-kt.2)) ∧
      (∀ kt : ℝ × ℝ, R.speed kt=(L i).speed (Real.pi-kt.1,-kt.2)) :=
    prop7_pi_clock_chart f t ht (StopProofs.stopSign i.1) (StopProofs.stopSign_cases i.1) (v i) (L i)
  let R := fun i => Classical.choose (hR i)
  have hRz (i : I) := (Classical.choose_spec (hR i)).1
  have hRoots : ∀ᶠ k in 𝓝 Real.pi, ∀ i : I,
      (tiedTick f k t).charpoly.eval ((R i).z (k,t))=0 := by
    apply eventually_all.mpr
    intro i
    have hm : ContinuousAt (fun k : ℝ => (k,t)) Real.pi := continuousAt_id.prodMk continuousAt_const
    exact hm.tendsto.eventually (R i).root
  have hm : Tendsto (fun k : ℝ => Real.pi-k) (𝓝[≠] Real.pi) (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : ContinuousAt (fun k : ℝ => Real.pi-k) Real.pi := continuousAt_const.sub continuousAt_id
      simpa only [sub_self] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {Real.pi}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with k hk
      change Real.pi-k≠0
      have hn : k≠Real.pi := by simpa using hk
      intro h
      apply hn
      linarith
  refine ⟨R,?_,?_⟩
  · intro i
    have hd : HasDerivAt (fun k => (L i).z (Real.pi-k,-t))
        (-((i.2.val:ℂ)/4)) Real.pi := by
      have hc := (hD i).scomp_of_eq Real.pi
        ((hasDerivAt_const Real.pi Real.pi).sub (hasDerivAt_id Real.pi)) (by simp)
      simpa [Function.comp_def] using! hc
    have hn : (L i).z (Real.pi-Real.pi,-t) ≠ 0 := by
      rw [sub_self, (L i).initial_z]
      rcases StopProofs.stopSign_cases i.1 with h | h <;> rw [h] <;> simp
    have hdiv := (hasDerivAt_const Real.pi (reciprocityPhase f)).div hd hn
    have heq : (fun k => (R i).z (k,t)) =
        (fun k => reciprocityPhase f/(L i).z (Real.pi-k,-t)) :=
      funext (fun k => hRz i (k,t))
    rw [heq]
    convert hdiv using 1
    rw [sub_self, (L i).initial_z]
    rcases i with ⟨b,e⟩
    cases b <;> norm_num [StopProofs.stopSign] <;> ring
  · filter_upwards [hm.eventually henum,hRoots.filter_mono nhdsWithin_le_nhds,
      StopProofs.running_punctured Real.pi] with k henum hroots hk
    intro ζ
    constructor
    · intro hζ
      have hzroot : (tiedTick f k t).charpoly.eval ζ=0 := by
        simpa only [tickRoots,Multiset.mem_toFinset,
          Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hζ
      have hz0 : ζ≠0 := by
        intro h
        have hn := ((prop6a_simple f k t hk ht).2 ζ hζ).1
        simp [h] at hn
      have hδ : reciprocityPhase f≠0 := Complex.exp_ne_zero _
      have hflip := prop7_tick_root_flip f k t hk ht ζ hzroot
      have hmζ : reciprocityPhase f/ζ∈tickRoots f (Real.pi-k) (-t) := by
        simpa only [tickRoots,Multiset.mem_toFinset,
          Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hflip
      obtain ⟨i,hi⟩ := (henum _).mp hmζ
      refine ⟨i,?_⟩
      rw [hRz]
      rw [← hi]
      field_simp
    · rintro ⟨i,rfl⟩
      simpa only [tickRoots,Multiset.mem_toFinset,
        Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hroots i
  
  
/-- Reciprocity preserves the real phase derivative at a stopped chart. -/
theorem pi_phase_readout (f : Flux) (E : ℝ) (b : Bool) :
    (-reciprocityPhase f*(E:ℂ)/4)/(Complex.I*(reciprocityPhase f/StopProofs.stopSign b)) =
      ((E:ℂ)/4)/(Complex.I*StopProofs.stopSign b) := by
  have hδ : reciprocityPhase f ≠ 0 := Complex.exp_ne_zero _
  cases b <;> simp only [StopProofs.stopSign, Bool.false_eq_true,
    ↓reduceIte]
  all_goals field_simp [hδ]
  all_goals norm_num [Complex.I_sq]
  all_goals ring
theorem running_pi_slopes (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : RunningBranches f t) (E : ℝ) (hE : (P f).eval E = -t) :
    ∃! j : Fin f.q, deriv (C.z j) Real.pi = -reciprocityPhase f*(E:ℂ)/4 ∧
      C.speed j Real.pi = rootWeight f E ∧
      (deriv (C.z j) Real.pi/(Complex.I*C.z j Real.pi)).re =
        -realSign ((P f).derivative.eval E)*E/4 := by
  classical
  have hx : (-t)/4 ∈ band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have hm : E ∈ levelRoots f ((-t)/4) := (mem_levelRoots_iff f _ _).mpr (by rw [hE]; ring)
  have hd := ((prop1_simple_roots f ((-t)/4) hx).2 E hm).2
  obtain ⟨L,hD,henum⟩ := pi_chart_family_derivative f t ht
  obtain ⟨b,hb,hbu⟩ := prop7_positive_stop_copy f E hd
  let i₀ : Bool × {e : ℝ // e ∈ levelRoots f ((-t)/4)} := (b,⟨E,hm⟩)
  obtain ⟨j,hz,hv⟩ := running_chart_matches C (L i₀) hb
  have hdj : deriv (C.z j) Real.pi = -reciprocityPhase f*(E:ℂ)/4 :=
    hz.deriv_eq.symm.trans (hD i₀).deriv
  have hsj : C.speed j Real.pi = StopProofs.stopSpeed f E (StopProofs.stopSign b) :=
    hv.self_of_nhds.symm.trans (L i₀).initial_speed
  have hzj : C.z j Real.pi = reciprocityPhase f/StopProofs.stopSign b :=
    hz.self_of_nhds.symm.trans (L i₀).initial_z
  have hread := positive_stopped_readout f E b hd hb
  refine ⟨j,⟨hdj,hsj.trans hread.1,?_⟩,?_⟩
  · rw [hdj,hzj]
    exact (congrArg Complex.re (pi_phase_readout f E b)).trans hread.2
  · intro j' hj'
    have hmem : ∀ᶠ k in 𝓝[≠] Real.pi, ∃ i, C.z j' k = (L i).z (k,t) := by
      filter_upwards [henum] with k hk
      apply (hk _).mp
      simpa only [tickRoots, Multiset.mem_toFinset,
        Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot] using C.root j' k
    have hlin : AnalyticAt ℝ (fun k : ℝ => (k,t)) Real.pi := analyticAt_id.prod analyticAt_const
    obtain ⟨i,hi⟩ := StopProofs.finite_analytic_choice (C.z j')
      (fun i k => (L i).z (k,t)) Real.pi (C.analytic_z j' Real.pi)
      (fun i => (L i).analytic_z.comp_of_eq hlin rfl) hmem
    have hs := StopProofs.clock_speed_germ f _ _ _ _ Real.pi
      (C.analytic_speed j' Real.pi).continuousAt
      ((L i).analytic_speed.comp_of_eq hlin rfl).continuousAt hi
      (Eventually.of_forall (C.running_speed j'))
      (hlin.continuousAt.tendsto.eventually (L i).running)
    have hp : 0 < StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1) := by
      have hs0 : C.speed j' Real.pi = (L i).speed (Real.pi,t) := hs.self_of_nhds
      rw [← (L i).initial_speed, ← hs0]
      exact C.positive j' Real.pi
    have he : i.2.val = E := by
      have hc : (-reciprocityPhase f*(i.2.val:ℂ)/4) = -reciprocityPhase f*(E:ℂ)/4 :=
        (hD i).deriv.symm.trans (hi.deriv_eq.symm.trans hj'.1)
      have hδ : -reciprocityPhase f ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
      apply Complex.ofReal_injective
      apply mul_left_cancel₀ hδ
      linear_combination 4*hc
    have hbi : i.1 = b := hbu i.1 (by simpa only [he] using hp)
    have hii : i = i₀ := Prod.ext hbi (Subtype.ext he)
    have hi' : C.z j' =ᶠ[𝓝 Real.pi] fun k => (L i₀).z (k,t) := by
      filter_upwards [hi] with k hk
      exact hk.trans (congrArg (fun i => (L i).z (k,t)) hii)
    exact running_germ_injective C Real.pi (hi'.trans hz)




end HarperSquare.ProveSite





