import HarperSquare.ProveWalk.MeanBranches
import HarperSquare.ProveWalk.ComplexStrip
import HarperSquare.ProveWalk.ContourShift

/-! Proposition 6.5, Step 2: apply holomorphic continuation
and the endpoint permutation to the actual physical branch functions.
The summed speed integral on a displaced turn is the real scan time. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set Metric
namespace HarperSquare.ProveWalk

structure BranchStrip {f : Flux} {t : ℝ} (C : IncreasingBranches f t) where
  radius : ℝ
  positive : 0 < radius
  z : Fin f.q → ℂ → ℂ
  speed : Fin f.q → ℂ → ℂ
  analytic_z : ∀ j w, w.re ∈ Icc (-1) (2*Real.pi+1) → |w.im| < radius → AnalyticAt ℂ (z j) w
  analytic_speed : ∀ j w, w.re ∈ Icc (-1) (2*Real.pi+1) → |w.im| < radius → AnalyticAt ℂ (speed j) w
  real_z : ∀ j (k : ℝ), z j k = C.z j k
  real_speed : ∀ j (k : ℝ), speed j k = (C.speed j k:ℂ)
  turn_z : ∀ w, ‖w‖ < radius → ∀ j, z j (w+((2*Real.pi:ℝ):ℂ)) = z (C.monodromy j) w
  turn_speed : ∀ w, ‖w‖ < radius → ∀ j, speed j (w+((2*Real.pi:ℝ):ℂ)) = speed (C.monodromy j) w

lemma exists_branchStrip {f : Flux} {t : ℝ} (C : IncreasingBranches f t) :
    Nonempty (BranchStrip C) := by
  obtain ⟨rz,hrz,Z,hZ,heZ⟩ := finite_complex_strip C.z C.analytic_z (-1) (2*Real.pi+1)
  have ha : ∀ j k, AnalyticAt ℝ (fun k : ℝ => (C.speed j k:ℂ)) k := fun j k =>
    (Complex.ofRealCLM.analyticAt _).comp (C.analytic_speed j k)
  obtain ⟨rs,hrs,S,hS,heS⟩ := finite_complex_strip (fun j k => (C.speed j k:ℂ)) ha (-1) (2*Real.pi+1)
  have h0 : (0:ℝ) ∈ Icc (-1) (2*Real.pi+1) := by constructor <;> linarith [Real.pi_pos]
  have hL : 2*Real.pi ∈ Icc (-1) (2*Real.pi+1) := by constructor <;> linarith [Real.pi_pos]
  have hZ0 : ∀ j, AnalyticAt ℂ (Z j) 0 := fun j => hZ j 0 ⟨by simpa using h0,by simpa using hrz⟩
  have hZL : ∀ j, AnalyticAt ℂ (Z j) (2*Real.pi:ℝ) := fun j =>
    hZ j (2*Real.pi:ℝ) ⟨by simpa using hL,by simpa using hrz⟩
  have hS0 : ∀ j, AnalyticAt ℂ (S j) 0 := fun j => hS j 0 ⟨by simpa using h0,by simpa using hrs⟩
  have hSL : ∀ j, AnalyticAt ℂ (S j) (2*Real.pi:ℝ) := fun j =>
    hS j (2*Real.pi:ℝ) ⟨by simpa using hL,by simpa using hrs⟩
  have hpz := complex_endpoint_permutation Z C.z C.monodromy (2*Real.pi) hZ0 hZL heZ C.turn_z
  have hps := complex_endpoint_permutation S (fun j k => (C.speed j k:ℂ)) C.monodromy
    (2*Real.pi) hS0 hSL heS (fun j k => by rw [C.turn_speed])
  obtain ⟨d,hd,hpair⟩ := Metric.mem_nhds_iff.mp (hpz.and hps)
  let r := min (min rz rs) d
  have hr : 0 < r := lt_min (lt_min hrz hrs) hd
  have hrz' : r ≤ rz := (min_le_left _ _).trans (min_le_left _ _)
  have hrs' : r ≤ rs := (min_le_left _ _).trans (min_le_right _ _)
  have hrd : r ≤ d := min_le_right _ _
  refine ⟨⟨r,hr,Z,S,?_,?_,heZ,heS,?_,?_⟩⟩
  · intro j w hw him
    exact hZ j w ⟨hw,him.trans_le hrz'⟩
  · intro j w hw him
    exact hS j w ⟨hw,him.trans_le hrs'⟩
  · intro w hw
    exact (hpair (by simpa only [mem_ball,dist_zero_right] using hw.trans_le hrd)).1
  · intro w hw
    exact (hpair (by simpa only [mem_ball,dist_zero_right] using hw.trans_le hrd)).2

lemma BranchStrip.shifted_scan_time {f : Flux} {t : ℝ} {C : IncreasingBranches f t}
    (S : BranchStrip C) (h : ℝ) (hh : |h| < S.radius) :
    (∫ k in (0:ℝ)..2*Real.pi, ∑ j, S.speed j ((k:ℂ)+h*Complex.I)) =
      ((∫ k in (0:ℝ)..2*Real.pi, R f k t):ℂ) := by
  let F : ℂ → ℂ := fun w => ∑ j, S.speed j w
  have hc := rectangle_contour_shift F (2*Real.pi) h (by
    intro w hre him
    have hreal : w.re ∈ Icc (-1) (2*Real.pi+1) := by
      rw [uIcc_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)] at hre
      constructor <;> linarith [hre.1,hre.2]
    have habs : |w.im| ≤ |h| := by
      simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc him
    have him' : |w.im| < S.radius := habs.trans_lt hh
    convert (Finset.univ.analyticAt_sum (fun j _ => S.analytic_speed j w hreal him')).differentiableAt using 1
    ext v
    simp [F]) (by
    intro y hy
    have hnorm : ‖(y:ℂ)*Complex.I‖ < S.radius := by
      have habs : |y| ≤ |h| := by simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc hy
      simpa using habs.trans_lt hh
    have hp := summed_endpoint_sides S.speed C.monodromy (2*Real.pi) ((y:ℂ)*Complex.I)
      (S.turn_speed _ hnorm)
    simpa only [F,add_comm ((y:ℂ)*Complex.I)] using hp)
  change (∫ k in (0:ℝ)..2*Real.pi, F ((k:ℂ)+h*Complex.I)) = _
  rw [hc]
  have he : (fun k : ℝ => F k) = (fun k => (R f k t:ℂ)) := by
    funext k
    dsimp only [F]
    simp_rw [S.real_speed]
    rw [C.density]
    push_cast
    rfl
  rw [he,intervalIntegral.integral_ofReal]

end HarperSquare.ProveWalk
