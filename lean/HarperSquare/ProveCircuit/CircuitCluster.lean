import HarperSquare.ProveCircuit.CircuitWindow
import HarperSquare.StopProofs.Reciprocity

/-! The zero-sum calculation determining the starting stopped rank in Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Set Filter
namespace HarperSquare.ProveCircuit

instance flux_rank_neZero (f : Flux) : NeZero (2*f.q) := ⟨by have := f.q_pos; omega⟩

lemma cluster_phase_sum (q : ℕ) (Θ : ℝ) :
    (∑ m : Fin (2*q), if m.val < q then Θ else Θ+Real.pi) = q*(2*Θ+Real.pi) := by
  rw [show 2*q = q+q by omega,Fin.sum_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd]
  have h1 : (∑ m : Fin q, if m.val < q then Θ else Θ+Real.pi) = q*Θ := by simp
  have h2 : (∑ m : Fin q, if q+m.val < q then Θ else Θ+Real.pi) = q*(Θ+Real.pi) := by simp <;> ring
  rw [h1,h2]
  ring

/-- The stopped cluster starts at m₀ ≡ -p (mod q). This is precisely the
zero-sum shifted-window calculation in the third paragraph of Proposition 7.1. -/
lemma cluster_start_congruence (f : Flux) (t : Fin (2*f.q) → ℝ)
    (a : Fin (2*f.q)) (Θ : ℝ) (hs : ∑ m, t m = 0)
    (hw : ∀ m, phaseWindow t a m = if m.val < f.q then Θ else Θ+Real.pi)
    (hΘ : phase Θ ^ 2 = -(omega f)⁻¹) : f.q ∣ a.val+f.p := by
  have hsum : 2*Real.pi*a.val = f.q*(2*Θ+Real.pi) := by
    calc
      _ = (∑ m, t m)+2*Real.pi*a.val := by rw [hs,zero_add]
      _ = ∑ m, phaseWindow t a m := (phaseWindow_sum t a).symm
      _ = ∑ m : Fin (2*f.q), if m.val < f.q then Θ else Θ+Real.pi :=
        Finset.sum_congr rfl (fun m _ => hw m)
      _ = _ := cluster_phase_sum f.q Θ
  have hp : phase (2*Θ+Real.pi) = phase (-(2*Real.pi*frequency f)) := by
    rw [StopProofs.phase_add]
    have hdouble : phase (2*Θ) = phase Θ ^ 2 := by
      rw [two_mul,StopProofs.phase_add,pow_two]
    rw [hdouble,hΘ]
    have hpi : phase Real.pi = -1 := by simp [phase,Complex.exp_pi_mul_I]
    rw [hpi]
    simp [omega,phase,Complex.exp_neg]
  obtain ⟨n,hn⟩ := (phase_eq_iff _ _).mp hp
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hfreq : (f.q:ℝ)*frequency f = f.p := by dsimp [frequency]; field_simp
  have he : (a.val:ℝ)+f.p = (n:ℝ)*f.q := by
    have hi : 2*Real.pi*((a.val:ℝ)+f.p-(n:ℝ)*f.q) = 0 := by
      linear_combination hsum + (f.q:ℝ)*hn - (2*Real.pi)*hfreq
    have hh := (mul_eq_zero.mp hi).resolve_left (by positivity : (2*Real.pi:ℝ)≠0)
    linarith
  have heZ : (a.val:ℤ)+f.p = n*f.q := by exact_mod_cast he
  have hd : (f.q:ℤ) ∣ (a.val:ℤ)+f.p := ⟨n,by rw [heZ]; ring⟩
  exact_mod_cast hd

end HarperSquare.ProveCircuit
