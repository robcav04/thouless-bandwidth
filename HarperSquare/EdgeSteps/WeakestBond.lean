import HarperSquare.ProveEdges.TiedGauge
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
open scoped Topology
open Set
namespace HarperSquare.EdgeSteps
open ProveEdges

lemma tied_negative_bond_power (f : Flux) (j : ℕ) :
    (-(omega f^j*tiedY f))^f.q = -1 := by
  have ho : (omega f^j)^f.q = 1 := by
    rw [← pow_mul,mul_comm j f.q,pow_mul,(omega_primitive f).pow_eq_one,one_pow]
  rw [neg_eq_neg_one_mul,mul_pow,mul_pow,ho,one_mul,tiedY_pow,pow_succ]
  calc
    _ = ((-1:ℂ)^f.q)^2*(-1) := by ring
    _ = ((-1:ℂ)^2)^f.q*(-1) := by rw [← pow_mul,mul_comm f.q 2,pow_mul]
    _ = -1 := by norm_num

/-- Proposition 9.5: the -Y_j run through all q-th roots of -1. -/
theorem tied_bonds_roots (f : Flux) :
    Set.range (fun j : Fin f.q => -(omega f^j.val*tiedY f)) =
      {z : ℂ | z^f.q = -1} := by
  letI : NeZero f.q := ⟨f.q_pos.ne'⟩
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    exact tied_negative_bond_power f j.val
  · intro hz
    have hY : -tiedY f ≠ 0 := by
      rw [tiedY,neg_neg]
      exact RowProofs.phase_ne_zero _
    have hbase : (-tiedY f)^f.q = -1 := by simpa using tied_negative_bond_power f 0
    have hratio : (z/(-tiedY f))^f.q = 1 := by
      rw [div_pow,hz,hbase,div_self (by norm_num : (-1:ℂ) ≠ 0)]
    obtain ⟨m,hmq,hm⟩ := (omega_primitive f).eq_pow_of_pow_eq_one hratio
    refine ⟨⟨m,hmq⟩,?_⟩
    change -(omega f^m*tiedY f) = z
    rw [hm]
    field_simp [neg_ne_zero.mp hY]
    <;> ring

lemma sine_lower_symmetric (a t : ℝ) (ha : 0 ≤ a) (haπ : a ≤ Real.pi/2)
    (hat : a ≤ t) (hta : t ≤ Real.pi-a) : Real.sin a ≤ Real.sin t := by
  by_cases ht : t ≤ Real.pi/2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht hat
  · have hp : Real.pi-t ≤ Real.pi/2 := by linarith
    have hh := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ a) hp (by linarith : a ≤ Real.pi-t)
    simpa only [Real.sin_pi_sub] using hh

lemma negative_root_chord_lower (q : ℕ) (hq : 0 < q) (z : ℂ) (hz : z^q = -1) :
    2*Real.sin (Real.pi/(2*q)) ≤ ‖1-z‖ := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqn : (q:ℝ) ≠ 0 := hqr.ne'
  let ρ := phase (Real.pi/q)
  let ζ := phase (2*Real.pi/q)
  have hρ : ρ ≠ 0 := RowProofs.phase_ne_zero _
  have hρq : ρ^q = -1 := by
    rw [← RowProofs.phase_nat_mul,show (q:ℝ)*(Real.pi/q) = Real.pi by field_simp,
      RowProofs.phase_pi]
  have hζ : IsPrimitiveRoot ζ q := by
    convert Complex.isPrimitiveRoot_exp q hq.ne' using 1
    unfold ζ phase
    congr 1
    push_cast
    ring
  have hratio : (z/ρ)^q = 1 := by rw [div_pow,hz,hρq,div_self (by norm_num : (-1:ℂ) ≠ 0)]
  obtain ⟨m,hmq,hm⟩ := hζ.eq_pow_of_pow_eq_one hratio
  let a := Real.pi/(2*q)
  let t := (2*(m:ℝ)+1)*Real.pi/(2*q)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hm1 : (m:ℝ)+1 ≤ q := by exact_mod_cast (Nat.succ_le_of_lt hmq)
  have ha : 0 < a := by dsimp [a]; positivity
  have haπ : a ≤ Real.pi/2 := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity : 0 < 2*(q:ℝ))).mpr
    have hh := mul_le_mul_of_nonneg_left hq1 Real.pi_pos.le
    nlinarith
  have hat : a ≤ t := by
    dsimp [a,t]
    apply (div_le_div_iff₀ (by positivity : 0 < 2*(q:ℝ)) (by positivity : 0 < 2*(q:ℝ))).mpr
    have hh := mul_nonneg hm0 Real.pi_pos.le
    nlinarith
  have hta : t ≤ Real.pi-a := by
    dsimp [a,t]
    apply (div_le_iff₀ (by positivity : 0 < 2*(q:ℝ))).mpr
    have hh := mul_le_mul_of_nonneg_left hm1 Real.pi_pos.le
    have he : (Real.pi-Real.pi/(2*(q:ℝ)))*(2*q) = 2*q*Real.pi-Real.pi := by field_simp
    rw [he]
    nlinarith
  have hzform : z = Complex.exp (((2*t:ℝ):ℂ)*Complex.I) := by
    calc
      z = (z/ρ)*ρ := (div_mul_cancel₀ z hρ).symm
      _ = ζ^m*ρ := by rw [hm]
      _ = phase ((m:ℝ)*(2*Real.pi/q)+Real.pi/q) := by
        rw [RowProofs.phase_add,RowProofs.phase_nat_mul]
      _ = _ := by
        unfold phase
        congr 1
        dsimp [t]
        push_cast
        field_simp
        <;> ring
  rw [hzform,AMOBackground.ChordLength.norm_one_sub_exp_double]
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  rw [abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (sine_lower_symmetric a t ha.le haπ hat hta) (by norm_num)

/-- The selected bond is the minimum, including the period-one case. -/
theorem tied_bond_minimum (f : Flux) :
    IsLeast (Set.range (fun j : Fin f.q => ‖1+omega f^j.val*tiedY f‖))
      (2*Real.sin (Real.pi/(2*f.q))) := by
  constructor
  · refine ⟨⟨0,f.q_pos⟩,?_⟩
    simpa using first_bond_norm f
  · rintro r ⟨j,rfl⟩
    simpa only [sub_neg_eq_add] using negative_root_chord_lower f.q f.q_pos
      (-(omega f^j.val*tiedY f)) (tied_negative_bond_power f j.val)

end HarperSquare.EdgeSteps
