import HarperSquare.ProveResults.CylinderCoordinates
import HarperSquare.ProveResults.Sampling
import Mathlib.MeasureTheory.Group.LIntegral

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

lemma ordered_measurable_entries (A : ℂ × ℂ → ℕ → Mat₂ ℂ)
    (hA : ∀ n i j, Measurable (fun p => A p n i j)) (n : ℕ) (i j : Fin 2) :
    Measurable (fun p => ordered (A p) n i j) := by
  induction n generalizing i j with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun p => ∑ k : Fin 2, A p n i k * ordered (A p) n k j)
    exact Finset.measurable_sum _ (fun k _ => (hA n i k).mul (ih k j))

lemma D_measurable (f : Flux) : Measurable (fun p : ℂ × ℂ => D f p.1 p.2) := by
  have hrow (n : ℕ) (i j : Fin 2) :
      Measurable (fun p : ℂ × ℂ => Frow f p.1 p.2 (-1) n i j) := by
    fin_cases i <;> fin_cases j <;> dsimp [Frow, rowOver] <;> fun_prop
  change Measurable (fun p : ℂ × ℂ => ∑ i : Fin 2,
    ordered (Frow f p.1 p.2 (-1)) f.q i i)
  exact Finset.measurable_sum _ (fun i _ => ordered_measurable_entries _ hrow f.q i i)

def angularSection (f : Flux) (t : ℝ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ k : Circle, if ‖D f u (fourier 1 k)‖ ≤ t then (1:ℝ≥0∞) else 0

lemma angularSection_real (f : Flux) (t u : ℝ) :
    angularSection f t u =
      volume {θ : ℝ | θ ∈ Ioc 0 (2*Real.pi) ∧ ‖D f u (phase θ)‖ ≤ t} := by
  let T : Set Circle := {k | ‖D f u (fourier 1 k)‖ ≤ t}
  have hT : MeasurableSet T := measurableSet_le
    (((D_measurable f).comp (measurable_const.prodMk (fourier 1).continuous.measurable)).norm)
    measurable_const
  have hmap := (AddCircle.measurePreserving_mk (2*Real.pi) 0).map_eq
  simp only [zero_add] at hmap
  have hmap' : Measure.map (fun k : ℝ => (k:Circle))
      (volume.restrict (Ioc 0 (2*Real.pi))) = volume := hmap
  have hcoe : Measurable (fun k : ℝ => (k:Circle)) :=
    (AddCircle.continuous_mk' (2*Real.pi)).measurable
  have hh := lintegral_map (μ := volume.restrict (Ioc 0 (2*Real.pi)))
    (g := fun k : ℝ => (k:Circle))
    (f := T.indicator (fun _ => (1:ℝ≥0∞))) (measurable_const.indicator hT) hcoe
  rw [hmap'] at hh
  change angularSection f t u = _
  have hleft : angularSection f t u = ∫⁻ k : Circle, T.indicator (fun _ => 1) k := rfl
  rw [hleft, hh]
  have hS : MeasurableSet {θ : ℝ | ‖D f u (phase θ)‖ ≤ t} := by
    apply measurableSet_le _ measurable_const
    exact ((D_measurable f).comp (measurable_const.prodMk
      (show Measurable phase from (by unfold phase; fun_prop : Continuous phase).measurable))).norm
  have he : (fun θ : ℝ => T.indicator (fun _ => (1:ℝ≥0∞)) (θ:Circle)) =
      {θ : ℝ | ‖D f u (phase θ)‖ ≤ t}.indicator (fun _ => 1) := by
    funext θ
    simp only [T, indicator, mem_setOf_eq, fourier_phase, Int.cast_one, one_mul]
  rw [he, lintegral_indicator hS, lintegral_const, one_mul,
    Measure.restrict_apply_univ, Measure.restrict_apply hS]
  congr 1
  ext θ
  simp only [mem_inter_iff, mem_setOf_eq, and_comm]

/-- Proposition B.2: momentum reversal equates the two signs of u. -/
lemma angularSection_neg (f : Flux) (t u : ℝ) : angularSection f t (-u) = angularSection f t u := by
  have hpi : (AddCircle.toCircle (Real.pi:Circle):ℂ) = -1 := by
    have hh := fourier_pi 1
    norm_num only [Nat.cast_one, Int.natCast_one, pow_one] at hh
    rw [fourier_one] at hh
    exact hh
  have hp (k : Circle) : fourier 1 ((Real.pi:Circle)+k) = -(fourier 1 k) := by
    simp only [fourier_apply, one_zsmul, AddCircle.toCircle_add, Circle.coe_mul, hpi, neg_one_mul]
  have hh := lintegral_add_left_eq_self (μ := (volume : Measure Circle))
    (fun k : Circle => if ‖D f (-u) (fourier 1 k)‖ ≤ t then (1:ℝ≥0∞) else 0)
    (Real.pi:Circle)
  unfold angularSection
  simp only [Complex.ofReal_neg]
  rw [← hh]
  apply lintegral_congr
  intro k
  rw [hp, prop7_negate_trace]

def cylinderStripVolume (f : Flux) (t : ℝ) : ℝ≥0∞ :=
  volume {p : ℝ × ℝ | p.2 ∈ Ioc 0 (2*Real.pi) ∧ ‖D f (Real.exp p.1) (phase p.2)‖ ≤ t}

lemma cylinderStrip_measurable (f : Flux) (t : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc 0 (2*Real.pi) ∧
      ‖D f (Real.exp p.1) (phase p.2)‖ ≤ t} := by
  apply (measurable_snd measurableSet_Ioc).inter
  change MeasurableSet {p : ℝ × ℝ | ‖D f (Real.exp p.1) (phase p.2)‖ ≤ t}
  apply measurableSet_le _ measurable_const
  have hu : Measurable (fun p : ℝ × ℝ => (Real.exp p.1:ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp measurable_fst)
  have hphase : Measurable phase := (by unfold phase; fun_prop : Continuous phase).measurable
  exact ((D_measurable f).comp (hu.prodMk (hphase.comp measurable_snd))).norm

lemma cylinderStripVolume_slices (f : Flux) (t : ℝ) :
    cylinderStripVolume f t = ∫⁻ y : ℝ, angularSection f t (Real.exp y) := by
  unfold cylinderStripVolume
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply (cylinderStrip_measurable f t)]
  apply lintegral_congr
  intro y
  rw [angularSection_real]
  rfl

lemma cylinderStripVolume_momentum (f : Flux) (t : ℝ) :
    cylinderStripVolume f t = ∫⁻ k in Ioo 0 Real.pi,
      ENNReal.ofReal (|Real.sin k|⁻¹) * angularSection f t (rapidity k) := by
  rw [cylinderStripVolume_slices, lintegral_cylinderY]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro k hk
  dsimp only
  rw [exp_cylinderY_positive k hk]

end HarperSquare.ProveResults
