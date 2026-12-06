import HarperSquare.LayerProofs.Algebra
import HarperSquare.Clock
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.LayerProofs

theorem character_shift_pi (ℓ : ℤ) (k : ℝ) :
    phase (-(ℓ:ℝ)*(k+Real.pi)) = phase (-(ℓ:ℝ)*k) * (-1:ℂ)^ℓ := by
  unfold phase
  have h : (((-(ℓ:ℝ)*(k+Real.pi)):ℝ):ℂ)*Complex.I =
      (((-(ℓ:ℝ)*k):ℝ):ℂ)*Complex.I + (ℓ:ℂ)*(-(Real.pi:ℂ)*Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul]
  simp [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]

theorem character_periodic (ℓ : ℤ) :
    Function.Periodic (fun k : ℝ => phase (-(ℓ:ℝ)*k)) (2*Real.pi) := by
  intro k
  change phase (-(ℓ:ℝ)*(k+2*Real.pi)) = phase (-(ℓ:ℝ)*k)
  rw [show k+2*Real.pi = (k+Real.pi)+Real.pi by ring,
    character_shift_pi, character_shift_pi, mul_assoc, ← mul_zpow]
  norm_num

theorem layer_level_parity (f : Flux) (ℓ : ℤ) (t : ℝ) (ht : |t| < 4) :
    B f ℓ (-t) = (-1:ℂ)^ℓ * B f ℓ t := by
  have hs (k : ℝ) : R f (k+Real.pi) t = R f k (-t) := by
    rw [show k+Real.pi = Real.pi-(-k) by ring, prop7.exchange f (-k) t ht,
      prop7.even_k f k (-t) (by simpa using ht)]
  have hp : Function.Periodic
      (fun k : ℝ => phase (-(ℓ:ℝ)*k)*(R f k t:ℂ)) (2*Real.pi) := by
    intro k
    dsimp only
    have hc := character_periodic ℓ k
    dsimp only at hc
    rw [hc, prop7.periodic f k t ht]
  have hi := hp.intervalIntegral_add_eq Real.pi 0
  have hshift := intervalIntegral.integral_comp_add_right
    (a := (0:ℝ)) (b := 2*Real.pi)
    (fun k : ℝ => phase (-(ℓ:ℝ)*k)*(R f k t:ℂ)) Real.pi
  simp only [zero_add] at hi hshift
  rw [show 2*Real.pi+Real.pi = Real.pi+2*Real.pi by ring] at hshift
  rw [← hshift] at hi
  simp_rw [character_shift_pi, hs] at hi
  have he : ∫ k in (0:ℝ)..2*Real.pi,
      phase (-(ℓ:ℝ)*k)*(-1:ℂ)^ℓ*(R f k (-t):ℂ) =
      (-1:ℂ)^ℓ * ∫ k in (0:ℝ)..2*Real.pi, phase (-(ℓ:ℝ)*k)*(R f k (-t):ℂ) := by
    simp_rw [mul_right_comm _ ((-1:ℂ)^ℓ), intervalIntegral.integral_mul_const]
    ring
  rw [he] at hi
  have hz : (-1:ℂ)^ℓ * (-1:ℂ)^ℓ = 1 := by rw [← mul_zpow]; norm_num
  unfold B
  have h := congrArg (fun a : ℂ => (-1:ℂ)^ℓ*a) hi
  simp only [← mul_assoc, hz, one_mul] at h
  rw [h]
  ring

theorem ordered_neg (A : ℕ → Mat₂ ℂ) (n : ℕ) :
    ordered (fun j => -A j) n = (-1:ℂ)^n • ordered A n := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    simp only [ordered, ih, Matrix.mul_smul, neg_mul, pow_succ]
    simp [smul_smul, mul_comm]

theorem trace_neg_control (f : Flux) (u z : ℂ) :
    D f (-u) z = (-1:ℂ)^f.q * D f u z := by
  have hr (j : ℕ) : Frow f (-u) z (-1) j = -Frow f u z (-1) j := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Frow, rowOver] <;> ring
  have he : Frow f (-u) z (-1) = fun j => -Frow f u z (-1) j := funext hr
  simp only [D, transfer, he, ordered_neg, Matrix.trace_smul, smul_eq_mul]

theorem odd_trace (f : Flux) (hq : Odd f.q) (u z : ℂ) : D f u (-z) = -D f u z := by
  have h := prop7_negate_trace f u (-z)
  rw [neg_neg, trace_neg_control, hq.neg_one_pow] at h
  simpa using h.symm

theorem odd_Dtheta (f : Flux) (hq : Odd f.q) (u z : ℂ) :
    Dtheta f u (-z) = -Dtheta f u z := by
  have hf : (fun a => D f u (-a)) = fun a => -D f u a := funext (odd_trace f hq u)
  have h := congrArg (fun g : ℂ → ℂ => deriv g z) hf
  simp only [deriv_comp_neg, deriv.fun_neg] at h
  have he : deriv (D f u) (-z) = deriv (D f u) z := neg_injective h
  simp only [Dtheta, he]
  ring

theorem root_of_trace (f : Flux) (k t : ℝ) (hk : Real.sin k ≠ 0) (ht : |t| < 4)
    (z : ℂ) (hz : z ≠ 0) (hD : D f (rapidity k) z = t) : z ∈ tickRoots f k t := by
  have hq : (f.q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt f.q_pos)
  have hc : Real.cos (Real.arccos (t/4)) = t/4 :=
    Real.cos_arccos (by rw [abs_lt] at ht; linarith) (by rw [abs_lt] at ht; linarith)
  have he := prop6a_chambers f (Real.arccos (t/4))
    (Real.arccos (t/4)/(f.q:ℝ)) k hk z hz
  rw [show (f.q:ℝ)*(Real.arccos (t/4)/(f.q:ℝ)) = Real.arccos (t/4) by field_simp [hq]] at he
  have hs : D f (rapidity k) z - phase (Real.arccos (t/4)) -
      (phase (Real.arccos (t/4)))⁻¹ - phase (Real.arccos (t/4)) -
      (phase (Real.arccos (t/4)))⁻¹ = 0 := by
    have hp := phase_pair (Real.arccos (t/4))
    rw [hc] at hp
    push_cast at hp
    rw [hD]
    linear_combination -2*hp
  rw [hs, mul_zero] at he
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr he)

theorem odd_tickRoots (f : Flux) (hq : Odd f.q) (k t : ℝ)
    (hk : Real.sin k ≠ 0) (ht : |t| < 4) :
    tickRoots f k (-t) = (tickRoots f k t).image Neg.neg := by
  have hm (s : ℝ) (hs : |s| < 4) (z : ℂ) (hz : z ∈ tickRoots f k s) :
      -z ∈ tickRoots f k (-s) := by
    obtain ⟨hn,hD,_⟩ := (prop6a_simple f k s hk hs).2 z hz
    apply root_of_trace f k (-s) hk (by simpa using hs) (-z)
    · exact neg_ne_zero.mpr (by intro h; simpa [h] using hn)
    · rw [odd_trace f hq, hD]; simp
  ext z
  simp only [Finset.mem_image]
  constructor
  · intro hz
    exact ⟨-z, by simpa using hm (-t) (by simpa using ht) z hz, neg_neg z⟩
  · rintro ⟨a,ha,rfl⟩
    exact hm t ht a ha

theorem odd_running (f : Flux) (hq : Odd f.q) (k t : ℝ) (ht : |t| < 4) :
    runningR f k (-t) = runningR f k t := by
  by_cases hk : Real.sin k = 0
  · simp [runningR, hk]
  · unfold runningR
    rw [odd_tickRoots f hq k t hk ht, Finset.sum_image]
    · congr 1
      apply Finset.sum_congr rfl
      intro z _
      simp [phaseSlope, odd_Dtheta f hq, inv_neg]
    · intro a _ b _ h
      exact neg_injective h

theorem odd_level_symmetry (f : Flux) (hq : Odd f.q) (k t : ℝ) (ht : |t| < 4) :
    R f k (-t) = R f k t := by
  unfold R
  simp_rw [odd_running f hq _ t ht]

theorem taylor_parity (f : Flux) (ℓ : ℤ) (d : ℕ) :
    (-1:ℂ)^d * layerTaylor f ℓ d = (-1:ℂ)^ℓ * layerTaylor f ℓ d := by
  have he : (fun t : ℝ => B f ℓ (-t)) =ᶠ[𝓝 0] fun t => (-1:ℂ)^ℓ * B f ℓ t := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 4)] with t ht
    apply layer_level_parity f ℓ t
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hd := (he.iteratedDeriv d).eq_of_nhds
  simp only [iteratedDeriv_comp_neg, neg_zero, iteratedDeriv_const_mul_field,
    Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] at hd
  unfold layerTaylor taylor
  simp only [Complex.real_smul]
  push_cast
  linear_combination (Nat.factorial d:ℂ)⁻¹*hd

end HarperSquare.LayerProofs
