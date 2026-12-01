import HarperSquare.ProveCircuit.CircuitEndpoint

/-! The returning zero-stop window is fixed by the zero-sum rule in Proposition 7.1. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Set Filter
namespace HarperSquare.ProveCircuit

lemma zero_window_normalized (q : ℕ) (hq : 0 < q) (y : Fin (2*q) → ℝ)
    (hm : Monotone y) (hw : ∀ i j, y i-y j ≤ 2*Real.pi)
    (hp : ∀ i, phase (y i)^2 = -1)
    (hc : (Finset.univ.filter (fun i => phase (y i) = phase (y ⟨0,by omega⟩))).card = q)
    (hs : ∑ i, y i = 0) :
    ∀ i, y i = if i.val < q then -Real.pi/2 else Real.pi/2 := by
  classical
  haveI : NeZero (2*q) := ⟨by omega⟩
  obtain ⟨a,Θ,hapos,haq,hwin,hΘ⟩ := stopped_window_clusters q hq y hm hw
    (fun i j => (hp i).trans (hp j).symm) hc
  have hsum : 2*Real.pi*a.val = q*(2*Θ+Real.pi) := by
    calc
      _ = (∑ i, y i)+2*Real.pi*a.val := by rw [hs,zero_add]
      _ = ∑ i, phaseWindow y a i := (phaseWindow_sum y a).symm
      _ = ∑ i : Fin (2*q), if i.val < q then Θ else Θ+Real.pi :=
        Finset.sum_congr rfl (fun i _ => hwin i)
      _ = _ := cluster_phase_sum q Θ
  have hΘ' : phase Θ ^ 2 = -1 := hΘ.trans (hp _)
  have hdouble : phase (2*Θ) = phase Real.pi := by
    rw [two_mul,StopProofs.phase_add,← pow_two,hΘ']
    simp [phase,Complex.exp_pi_mul_I]
  obtain ⟨n,hn⟩ := (phase_eq_iff _ _).mp hdouble
  have he : (a.val:ℝ) = (q:ℝ)*((n:ℝ)+1) := by
    have hh : 2*Real.pi*((a.val:ℝ)-(q:ℝ)*((n:ℝ)+1)) = 0 := by
      linear_combination hsum+(q:ℝ)*hn
    have hz := (mul_eq_zero.mp hh).resolve_left (by positivity : (2*Real.pi:ℝ)≠0)
    linarith
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hap : (0:ℝ) < a.val := by exact_mod_cast hapos
  have hal : (a.val:ℝ) ≤ q := by exact_mod_cast haq
  have hnpos : 0 < (n:ℝ)+1 := by
    by_contra h
    have hh := mul_nonpos_of_nonneg_of_nonpos hqr.le (le_of_not_gt h)
    rw [← he] at hh
    exact (not_le_of_gt hap) hh
  have hnle : (n:ℝ)+1 ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hqr).mp
    simpa only [← he,mul_one] using hal
  have hnp : (0:ℤ) < n+1 := by exact_mod_cast hnpos
  have hnl : n+1 ≤ (1:ℤ) := by exact_mod_cast hnle
  have hn0 : n = 0 := by omega
  have hTheta : Θ = Real.pi/2 := by rw [hn0] at hn; simp only [Int.cast_zero,zero_mul,add_zero] at hn; linarith
  have ha : a.val = q := by rw [hn0] at he; norm_num at he; exact_mod_cast he
  let aq : Fin (2*q) := ⟨q,by omega⟩
  have haq' : a = aq := Fin.ext ha
  rw [haq',hTheta] at hwin
  intro i
  let r := rankRotation aq i
  have hr : rankRotation aq r = i := by
    apply Fin.ext
    dsimp only [r]
    rw [rankRotation_val,rankRotation_val]
    dsimp only [aq]
    split_ifs <;> have := i.isLt <;> omega
  have hv := rankRotation_val aq i
  change r.val = _ at hv
  have hh := hwin r
  unfold phaseWindow at hh
  rw [hr] at hh
  by_cases hi : i.val < q
  · have hn : i.val+aq.val < 2*q := by dsimp [aq]; omega
    rw [if_pos hn] at hv
    have h1 : ¬r.val+aq.val < 2*q := by dsimp [aq] at *; omega
    have h2 : ¬r.val < q := by dsimp [aq] at *; omega
    rw [if_neg h1,if_neg h2] at hh
    rw [if_pos hi]
    linarith
  · have hn : ¬i.val+aq.val < 2*q := by dsimp [aq]; omega
    rw [if_neg hn] at hv
    have h1 : r.val+aq.val < 2*q := by dsimp [aq] at *; have := i.isLt; omega
    have h2 : r.val < q := by dsimp [aq] at *; have := i.isLt; omega
    rw [if_pos h1,if_pos h2,add_zero] at hh
    rw [if_neg hi]
    exact hh

end HarperSquare.ProveCircuit
