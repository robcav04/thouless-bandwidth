import HarperSquare.ProveCircuit.CircuitLifted
import HarperSquare.ProveCircuit.CircuitLimits

/-! Actual stopped spectra and ordered lifts for Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Set Filter
namespace HarperSquare.ProveCircuit

lemma signed_zero_values (f : Flux) (t : ℝ) (ht : |t| < 4) (C : SignedBranches f t)
    (i : Bool × Fin f.q) : C.z i 0 = Complex.I ∨ C.z i 0 = -Complex.I := by
  obtain ⟨e,he⟩ := signed_zero_atlas f t ht C
  rw [(he i).1]
  exact StopProofs.stopSign_cases _

lemma signed_zero_minusI_count (f : Flux) (t : ℝ) (ht : |t| < 4) (C : SignedBranches f t) :
    (Finset.univ.filter (fun i => C.z i 0 = -Complex.I)).card = f.q := by
  classical
  obtain ⟨e,he⟩ := signed_zero_atlas f t ht C
  have hp (i : Bool × Fin f.q) : C.z i 0 = -Complex.I ↔ (e i).1 = false := by
    rw [(he i).1]
    change StopProofs.stopSign (e i).1 = StopProofs.stopSign false ↔ _
    exact stopSign_injective.eq_iff
  simp_rw [hp]
  rw [bool_fiber_card]
  have hx : t/4 ∈ band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  simp [(prop1_simple_roots f (t/4) hx).1]

lemma physical_zero_lifts (f : Flux) (t : ℝ) (ht : |t| < 4) (C : SignedBranches f t) :
    Nonempty (OrderedPhaseFamily f t C 0 (-Real.pi/2)) := by
  have hphase : phase (-Real.pi/2) = -Complex.I := by
    simpa [phase] using Complex.exp_neg_pi_div_two_mul_I
  apply ordered_physical_lifts f t C 0 (-Real.pi/2)
  · intro i
    rw [hphase,neg_neg]
    exact (signed_zero_values f t ht C i).symm
  · simpa only [hphase] using signed_zero_minusI_count f t ht C
  · exact signed_zero_jet_injective f t ht C

lemma physical_zero_ordered (f : Flux) (t : ℝ) (C : SignedBranches f t)
    (A : OrderedPhaseFamily f t C 0 (-Real.pi/2)) :
    ∀ k ∈ Ioo (0:ℝ) Real.pi, StrictMono (fun i => A.theta i k) ∧
      ∀ i j, A.theta i k-A.theta j k < 2*Real.pi := by
  apply initial_phase_order f.q f.q_pos 0 Real.pi (-Real.pi/2) Real.pi_pos
    A.theta A.continuous (fun i => A.d i 0) (fun i => A.derivative i 0) A.initial A.sorted_slopes
  intro k hk i j hij
  apply A.rank.injective
  apply C.distinct k (Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2).ne'
  simpa only [A.phase] using hij

lemma physical_zero_sum (f : Flux) (t : ℝ) (C : SignedBranches f t)
    (A : OrderedPhaseFamily f t C 0 (-Real.pi/2)) (k : ℝ) : ∑ i, A.theta i k = 0 := by
  have he : 2*(-Real.pi/2)+Real.pi = 0 := by ring
  simpa only [he,mul_zero] using A.phase_sum k

lemma physical_pi_square (f : Flux) (t : ℝ) (ht : |t| < 4) (C : SignedBranches f t)
    (i : Bool × Fin f.q) : C.z i Real.pi ^ 2 = -(omega f)⁻¹ := by
  obtain ⟨e,he⟩ := signed_pi_atlas f t ht C
  have hω : omega f ≠ 0 := Complex.exp_ne_zero _
  have hd := StopProofs.reciprocity_square f
  apply mul_right_cancel₀ hω
  have hz : C.z i Real.pi ^ 2 = -(reciprocityPhase f)^2 := by
    rw [(he i).1,div_pow]
    rcases StopProofs.stopSign_cases (e i).1 with h | h <;> rw [h] <;> simp [div_neg]
  rw [hz,neg_mul,hd]
  field_simp

lemma translated_zero_values (f : Flux) (t : ℝ) (ht : |t| < 4) (C : SignedBranches f t)
    (i : Bool × Fin f.q) : C.z i (2*Real.pi) = Complex.I ∨ C.z i (2*Real.pi) = -Complex.I := by
  have hz := C.turn_z i 0
  simp only [zero_add] at hz
  rw [hz]
  exact signed_zero_values f t ht C _

lemma translated_zero_cluster_count (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : SignedBranches f t) (i : Bool × Fin f.q) :
    (Finset.univ.filter (fun j => C.z j (2*Real.pi) = C.z i (2*Real.pi))).card = f.q := by
  classical
  have hz (j) : C.z j (2*Real.pi) = C.z (C.monodromy j) 0 := by simpa only [zero_add] using C.turn_z j 0
  simp_rw [hz]
  rw [card_filter_equiv C.monodromy (fun j => C.z j 0 = C.z (C.monodromy i) 0)]
  exact signed_zero_cluster_count f t ht C _

lemma translated_zero_jet_injective (f : Flux) (t : ℝ) (ht : |t| < 4) (C : SignedBranches f t) :
    Function.Injective (fun i => (C.z i (2*Real.pi),deriv (C.z i) (2*Real.pi))) := by
  intro i j hij
  apply C.monodromy.injective
  apply signed_zero_jet_injective f t ht C
  have hz (j) : C.z j (2*Real.pi) = C.z (C.monodromy j) 0 := by simpa only [zero_add] using C.turn_z j 0
  have hd (j) : deriv (C.z j) (2*Real.pi) = deriv (C.z (C.monodromy j)) 0 :=
    by simpa only [zero_add] using signed_turn_derivative f t C j 0
  simpa only [hz,hd] using hij

end HarperSquare.ProveCircuit
