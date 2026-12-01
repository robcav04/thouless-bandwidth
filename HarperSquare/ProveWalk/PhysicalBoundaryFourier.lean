import HarperSquare.ProveWalk.UpperPhysicalOrientation
import HarperSquare.ProveWalk.CircuitElapsedIntegral
import HarperSquare.ProveWalk.CircuitTurnIntegrals
import HarperSquare.ProveWalk.HorizontalIntegralStart
import HarperSquare.ProveWalk.StripPowerContour
import HarperSquare.LayerProofs.FourierParity

/-! Proposition 7.3 Step 3: one period on the upper
physical line traverses each increasing branch once. Reparametrize by
elapsed time, cancel the periodic vertical sides, and use scan evenness
for negative layer indices. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma phase_momentum_power (k : ℝ) (n : ℕ) : phase (-k)^n = phase (-(n:ℝ)*k) := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [pow_succ,ih,← RowProofs.phase_add]
    congr 1
    push_cast
    ring

lemma reflection_strip_layers {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1) (h : ℝ) (hpos : 0 < h)
    (hper : Preprint.OrbitPeriod Γ (4*K x))
    (hupper : ∀ v : ℝ, ‖Γ.w ((v:ℂ)+(h:ℂ)*Complex.I)‖ = 1)
    (hstrip : ∀ t : ℂ, |t.im| < h → AnalyticAt ℂ Γ.w t ∧ ‖Γ.w t‖ < 1) :
    ∀ ℓ : ℤ, B f ℓ (4*x) = (2*Real.pi:ℂ)⁻¹ * ∫ v in (0:ℝ)..(4*K x), Γ.w v^ℓ.natAbs := by
  obtain ⟨s,a,m,hsi,ha,hua,hza,hinit,hp⟩ := upper_physical_increasing_match C Γ hx h hpos hupper hstrip
  have hNat (n : ℕ) : B f (n:ℤ) (4*x) =
      (2*Real.pi:ℂ)⁻¹ * ∫ v in (0:ℝ)..(4*K x), Γ.w v^n := by
    have hElapsed := circuit_elapsed_power_integral C hx m a ha hp (shiftOrbit Γ s) hua hza hinit n
    have hScan := C.full_turn_scan_integral hx m hp n
    have hStart := orbit_horizontal_start_integral Γ (4*K x) h hper s hsi n
    have hContour := strip_power_contour_shift Γ (4*K x) h hpos hper hupper hstrip n
    have hi := hScan.symm.trans (hElapsed.symm.trans (hStart.trans hContour))
    unfold B
    simp only [Int.cast_natCast]
    simp_rw [← phase_momentum_power]
    rw [hi]
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  intro ℓ
  have habs : B f ℓ (4*x) = B f (ℓ.natAbs:ℤ) (4*x) := by
    rcases le_total 0 ℓ with hℓ | hℓ
    · rw [Int.natCast_natAbs,abs_of_nonneg hℓ]
    · rw [Int.natCast_natAbs,abs_of_nonpos hℓ]
      exact (LayerProofs.layer_index_symmetry f ℓ (4*x) ht).symm
  rw [habs]
  exact hNat ℓ.natAbs

end HarperSquare.ProveWalk
