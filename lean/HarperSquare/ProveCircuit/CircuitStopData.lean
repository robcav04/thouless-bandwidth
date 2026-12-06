import HarperSquare.ProveCircuit.CircuitStopAtlas
import HarperSquare.ProveCircuit.CircuitPhase
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Distinct stopped jets and the two cluster multiplicities in Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Set Filter
namespace HarperSquare.ProveCircuit

lemma stopSign_injective : Function.Injective StopProofs.stopSign := by
  intro b c h
  cases b <;> cases c <;> simp_all [StopProofs.stopSign,Complex.ext_iff] <;> norm_num at *

lemma signed_zero_jet_injective (f : Flux) (t : ℝ) (ht : |t| < 4) (C : SignedBranches f t) :
    Function.Injective (fun i => (C.z i 0,deriv (C.z i) 0)) := by
  obtain ⟨e,he⟩ := signed_zero_atlas f t ht C
  intro i j hij
  have hz := congrArg Prod.fst hij
  have hd := congrArg Prod.snd hij
  change C.z i 0 = C.z j 0 at hz
  change deriv (C.z i) 0 = deriv (C.z j) 0 at hd
  rw [(he i).1,(he j).1] at hz
  rw [(he i).2.deriv,(he j).2.deriv] at hd
  have hE : (e i).2.val = (e j).2.val := by
    have hh : ((e i).2.val : ℂ) = ((e j).2.val : ℂ) := by linear_combination 4*hd
    exact_mod_cast hh
  apply e.injective
  exact Prod.ext (stopSign_injective hz) (Subtype.ext hE)

lemma signed_pi_jet_injective (f : Flux) (t : ℝ) (ht : |t| < 4) (C : SignedBranches f t) :
    Function.Injective (fun i => (C.z i Real.pi,deriv (C.z i) Real.pi)) := by
  obtain ⟨e,he⟩ := signed_pi_atlas f t ht C
  have hδ : reciprocityPhase f ≠ 0 := Complex.exp_ne_zero _
  intro i j hij
  have hz := congrArg Prod.fst hij
  have hd := congrArg Prod.snd hij
  change C.z i Real.pi = C.z j Real.pi at hz
  change deriv (C.z i) Real.pi = deriv (C.z j) Real.pi at hd
  rw [(he i).1,(he j).1] at hz
  rw [(he i).2.deriv,(he j).2.deriv] at hd
  have hE : (e i).2.val = (e j).2.val := by
    have hh : ((e i).2.val : ℂ) = ((e j).2.val : ℂ) := by
      apply mul_left_cancel₀ hδ
      linear_combination -4*hd
    exact_mod_cast hh
  have hs1 : StopProofs.stopSign (e i).1 ≠ 0 := by
    rcases StopProofs.stopSign_cases (e i).1 with h | h <;> simp [h]
  have hs2 : StopProofs.stopSign (e j).1 ≠ 0 := by
    rcases StopProofs.stopSign_cases (e j).1 with h | h <;> simp [h]
  have hb : (e i).1 = (e j).1 := by
    apply stopSign_injective
    have hh := (div_eq_div_iff hs1 hs2).mp hz
    exact (mul_left_cancel₀ hδ hh).symm
  apply e.injective
  exact Prod.ext hb (Subtype.ext hE)

lemma bool_fiber_card {ι E : Type*} [Fintype ι] [Fintype E] (e : ι ≃ Bool × E) (b : Bool) :
    (Finset.univ.filter (fun i => (e i).1 = b)).card = Fintype.card E := by
  classical
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Equiv.sum_comp e (fun j : Bool × E => if j.1=b then (1:ℕ) else 0)]
  rw [Fintype.sum_prod_type]
  cases b <;> simp [Fintype.sum_bool]

lemma reciprocity_stop_injective (f : Flux) :
    Function.Injective (fun b : Bool => reciprocityPhase f / StopProofs.stopSign b) := by
  have hδ : reciprocityPhase f ≠ 0 := Complex.exp_ne_zero _
  intro b c h
  have hb : StopProofs.stopSign b ≠ 0 := by
    rcases StopProofs.stopSign_cases b with h | h <;> simp [h]
  have hc : StopProofs.stopSign c ≠ 0 := by
    rcases StopProofs.stopSign_cases c with h | h <;> simp [h]
  apply stopSign_injective
  exact (mul_left_cancel₀ hδ ((div_eq_div_iff hb hc).mp h)).symm

lemma signed_zero_cluster_count (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : SignedBranches f t) (i : Bool × Fin f.q) :
    (Finset.univ.filter (fun j => C.z j 0 = C.z i 0)).card = f.q := by
  classical
  obtain ⟨e,he⟩ := signed_zero_atlas f t ht C
  have hp (j : Bool × Fin f.q) : C.z j 0=C.z i 0 ↔ (e j).1=(e i).1 := by
    rw [(he j).1,(he i).1]
    exact stopSign_injective.eq_iff
  simp_rw [hp]
  rw [bool_fiber_card]
  have hx : t/4 ∈ band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  simp [(prop1_simple_roots f (t/4) hx).1]

lemma signed_pi_cluster_count (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : SignedBranches f t) (i : Bool × Fin f.q) :
    (Finset.univ.filter (fun j => C.z j Real.pi = C.z i Real.pi)).card = f.q := by
  classical
  obtain ⟨e,he⟩ := signed_pi_atlas f t ht C
  have hp (j : Bool × Fin f.q) : C.z j Real.pi=C.z i Real.pi ↔ (e j).1=(e i).1 := by
    rw [(he j).1,(he i).1]
    exact (reciprocity_stop_injective f).eq_iff
  simp_rw [hp]
  rw [bool_fiber_card]
  have hx : (-t)/4 ∈ band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  simp [(prop1_simple_roots f ((-t)/4) hx).1]

lemma signed_turn_derivative (f : Flux) (t : ℝ) (C : SignedBranches f t)
    (i : Bool × Fin f.q) (k : ℝ) :
    deriv (C.z i) (k+2*Real.pi) = deriv (C.z (C.monodromy i)) k := by
  have h := congrArg (fun g : ℝ → ℂ => deriv g k) (funext (C.turn_z i))
  simpa only [deriv_comp_add_const] using h

lemma phase_derivative (u : ℝ → ℝ) (a d : ℝ) (hd : HasDerivAt u d a) :
    HasDerivAt (fun k => phase (u k)) (phase (u a)*((d:ℂ)*Complex.I)) a := by
  exact (Complex.hasDerivAt_exp _).comp a (hd.ofReal_comp.mul_const Complex.I)

/-- Passing from complex stopped jets to real phase jets loses no information. -/
lemma phase_jets_injective {ι : Type*} (z : ι → ℝ → ℂ) (u : ι → ℝ → ℝ)
    (a : ℝ) (d : ι → ℝ) (hd : ∀ i, HasDerivAt (u i) (d i) a)
    (hp : ∀ i k, phase (u i k) = z i k)
    (hinj : Function.Injective (fun i => (z i a,deriv (z i) a))) :
    Function.Injective (fun i => (u i a,d i)) := by
  intro i j hij
  have hu := congrArg Prod.fst hij
  have hD := congrArg Prod.snd hij
  change u i a = u j a at hu
  change d i = d j at hD
  apply hinj
  apply Prod.ext
  · change z i a = z j a
    rw [← hp,← hp,hu]
  · have hdi : deriv (z i) a = phase (u i a)*((d i:ℂ)*Complex.I) := by
      exact ((phase_derivative (u i) a (d i) (hd i)).congr_of_eventuallyEq
        (Eventually.of_forall (fun k => (hp i k).symm))).deriv
    have hdj : deriv (z j) a = phase (u j a)*((d j:ℂ)*Complex.I) := by
      exact ((phase_derivative (u j) a (d j) (hd j)).congr_of_eventuallyEq
        (Eventually.of_forall (fun k => (hp j k).symm))).deriv
    change deriv (z i) a = deriv (z j) a
    rw [hdi,hdj,hu,hD]

end HarperSquare.ProveCircuit
