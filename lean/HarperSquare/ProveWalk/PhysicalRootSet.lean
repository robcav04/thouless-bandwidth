import HarperSquare.ProveWalk.AxialEigenmode
import HarperSquare.EnergyLaurent

/-! The infinite physical evaluation sets used in Proposition 6.1:
varying the east wrap gives infinitely many tick roots, while a running
half-turn gives infinitely many real rapidities. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Matrix Polynomial Set
namespace HarperSquare.ProveWalk

lemma tick_exists_nonzero_root (f : Flux) (a b k : ℝ) :
    ∃ z : ℂ, z ≠ 0 ∧ (tick f a b k).charpoly.eval z = 0 := by
  have hd : 0 < (tick f a b k).charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact Nat.mul_pos (by decide) f.q_pos
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (tick f a b k).charpoly
    (Polynomial.natDegree_pos_iff_degree_pos.mp hd).ne'
  refine ⟨z,?_,hz⟩
  have hn := RowProofs.unitary_root_norm (tick f a b k) (tick_unitary f a b k) z hz
  intro he
  simpa [he] using hn

lemma tick_root_level (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (hroot : (tick f a b k).charpoly.eval z = 0) :
    D f (rapidity k) z = (phase a+(phase a)⁻¹)+
      (phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹) := by
  rw [prop6a_chambers f a b k hk z hz] at hroot
  have hc : (z/r (rapidity k))^f.q ≠ 0 :=
    pow_ne_zero _ (div_ne_zero hz (RowProofs.rapidity_controls k hk).2.1)
  have he := (mul_eq_zero.mp hroot).resolve_left hc
  linear_combination he

def physicalTickRootUnits (f : Flux) (k b : ℝ) : Set ℂˣ :=
  {z | ∃ a : ℝ, (tick f a b k).charpoly.eval (z:ℂ) = 0}

lemma physicalTickRootUnits_infinite (f : Flux) (k b : ℝ) (hk : Real.sin k ≠ 0) :
    (physicalTickRootUnits f k b).Infinite := by
  intro hfin
  have hcos : (Set.range Real.cos).Finite := by
    apply (hfin.image (fun z : ℂˣ =>
      ((D f (rapidity k) z).re-2*Real.cos ((f.q:ℝ)*b))/2)).subset
    rintro y ⟨a,rfl⟩
    obtain ⟨z,hz,hroot⟩ := tick_exists_nonzero_root f a b k
    refine ⟨Units.mk0 z hz,⟨a,hroot⟩,?_⟩
    have he := tick_root_level f a b k hk z hz hroot
    rw [RowProofs.phase_add_inv,RowProofs.phase_add_inv] at he
    have hre := congrArg Complex.re he
    simp only [Complex.add_re,Complex.ofReal_re] at hre
    change ((D f (rapidity k) z).re-2*Real.cos ((f.q:ℝ)*b))/2 = Real.cos a
    linarith
  exact Real.range_cos_infinite hcos

lemma rapidity_injective_halfturn : Set.InjOn rapidity (Ioo (0:ℝ) Real.pi) := by
  intro k hk l hl he
  have hinv (s : ℝ) : (rapidity s)⁻¹ = Real.tan (s/2) := by
    simp [rapidity,Real.tan_eq_sin_div_cos]
  have ht : Real.tan (k/2) = Real.tan (l/2) := by
    rw [← hinv,← hinv,he]
  have hh := Real.injOn_tan
    (show k/2 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [hk.1,hk.2,Real.pi_pos])
    (show l/2 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [hl.1,hl.2,Real.pi_pos]) ht
  linarith

abbrev RunningHalfturn := Ioo (0:ℝ) Real.pi

def runningUnit (k : RunningHalfturn) : ℂˣ :=
  Units.mk0 (rapidity k.val)
    (RowProofs.rapidity_controls k.val (Real.sin_pos_of_pos_of_lt_pi k.property.1 k.property.2).ne').1

lemma runningUnit_injective : Function.Injective runningUnit := by
  intro k l h
  have hc := congrArg (fun u : ℂˣ => (u:ℂ)) h
  have he : rapidity k.val = rapidity l.val := Complex.ofReal_injective hc
  exact Subtype.ext (rapidity_injective_halfturn k.property l.property he)

lemma runningUnit_range_infinite : (Set.range runningUnit).Infinite := by
  letI : Infinite RunningHalfturn := (Set.Ioo_infinite Real.pi_pos).to_subtype
  exact Set.infinite_range_of_injective runningUnit_injective

lemma phaseUnit_range_infinite : (Set.range energyPhaseUnit).Infinite := by
  intro hfin
  have he : (fun u : ℂˣ => (u:ℂ)) '' Set.range energyPhaseUnit = Set.range phase := by
    ext z
    constructor
    · rintro ⟨u,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨energyPhaseUnit a,⟨a,rfl⟩,rfl⟩
  have hf := hfin.image (fun u : ℂˣ => (u:ℂ))
  rw [he] at hf
  exact phase_range_infinite hf

end HarperSquare.ProveWalk
