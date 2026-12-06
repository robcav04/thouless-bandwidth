import HarperSquare.Core
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Order.Filter.AtTopBot.Interval
noncomputable section
open scoped Topology
open Set Metric Filter MeasureTheory
namespace HarperSquare.Preprint

-- Proposition 8.2 Step 1: differentiate the angular average on a common
-- complex neighborhood; compactness gives the local dominating constant.
lemma angular_integral_hasDerivAt (F F' : ℂ → ℝ → ℂ) (R : ℝ)
    (hF : ∀ z, ‖z‖ < R → Continuous (F z))
    (hF' : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) (ball 0 R ×ˢ univ))
    (hD : ∀ z a, ‖z‖ < R → HasDerivAt (F · a) (F' z a) z)
    (a b : ℝ) (hab : a ≤ b) (z : ℂ) (hz : ‖z‖ < R) :
    HasDerivAt (fun w => ∫ t in a..b, F w t) (∫ t in a..b, F' z t) z := by
  let δ : ℝ := (R-‖z‖)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsub : closedBall z δ ⊆ ball (0:ℂ) R := by
    intro w hw
    have hd := mem_closedBall.mp hw
    have hn : ‖w‖ ≤ dist w z+‖z‖ := by
      rw [dist_eq_norm]
      calc
        ‖w‖ = ‖(w-z)+z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w-z‖+‖z‖ := norm_add_le _ _
    simp only [mem_ball,dist_zero_right]
    dsimp [δ] at hd
    linarith
  have hc : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) (closedBall z δ ×ˢ Icc a b) :=
    hF'.mono (fun p hp => ⟨hsub hp.1,mem_univ _⟩)
  obtain ⟨K,hK⟩ := ((isCompact_closedBall z δ).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hFc (w : ℂ) (hw : w ∈ ball z δ) : Continuous (F w) :=
    hF w (by simpa only [mem_ball,dist_zero_right] using hsub (ball_subset_closedBall hw))
  have hF'c : Continuous (F' z) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hp : (z,t) ∈ ball (0:ℂ) R ×ˢ (univ:Set ℝ) :=
      ⟨by simpa only [mem_ball,dist_zero_right] using hz,mem_univ _⟩
    have ho : IsOpen (ball (0:ℂ) R ×ˢ (univ:Set ℝ)) := isOpen_ball.prod isOpen_univ
    exact (hF'.continuousAt (ho.mem_nhds hp)).comp (continuousAt_const.prodMk continuousAt_id)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (μ := volume.restrict (Ioc a b)) (s := ball z δ)
    (bound := fun _ => K) (ball_mem_nhds z hδ)
    (by filter_upwards [ball_mem_nhds z hδ] with w hw; exact (hFc w hw).aestronglyMeasurable)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp ((hF z hz).intervalIntegrable a b))
    hF'c.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro w hw
      exact hK (w,t) ⟨ball_subset_closedBall hw,⟨ht.1.le,ht.2⟩⟩)
    (integrable_const K)
    (by
      filter_upwards with t
      intro w hw
      exact hD w t (by simpa only [mem_ball,dist_zero_right] using hsub (ball_subset_closedBall hw)))
  simpa only [intervalIntegral.integral_of_le hab] using hh.2

end HarperSquare.Preprint

noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.Preprint

lemma summable_geometric_natAbs (ρ M : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun ℓ : ℤ => M*ρ^ℓ.natAbs) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa only [Int.natAbs_natCast,Int.natAbs_neg] using
    (summable_geometric_of_lt_one hρ hρ1).mul_left M

lemma fourier_geometric_convergence {X : Type*} (F : ℤ → X → ℂ)
    (k : X → ℝ) (S : Set X) (M ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hB : ∀ ℓ x, x ∈ S → ‖F ℓ x‖ ≤ M*ρ^ℓ.natAbs) :
    (∀ x ∈ S, Summable (fun ℓ : ℤ => F ℓ x*phase ((ℓ:ℝ)*k x))) ∧
    TendstoUniformlyOn
      (fun n : ℕ => fun x => ∑ ℓ ∈ Finset.Icc (-(n:ℤ)) n, F ℓ x*phase ((ℓ:ℝ)*k x))
      (fun x => ∑' ℓ : ℤ, F ℓ x*phase ((ℓ:ℝ)*k x)) atTop S := by
  have hu := summable_geometric_natAbs ρ M hρ hρ1
  have hb (ℓ : ℤ) (x : X) (hx : x ∈ S) :
      ‖F ℓ x*phase ((ℓ:ℝ)*k x)‖ ≤ M*ρ^ℓ.natAbs := by
    have hp : ‖phase ((ℓ:ℝ)*k x)‖ = 1 := by simp [phase,Complex.norm_exp]
    simpa only [norm_mul,hp,mul_one] using hB ℓ x hx
  refine ⟨fun x hx => Summable.of_norm_bounded hu (fun ℓ => hb ℓ x hx),?_⟩
  have hh := tendstoUniformlyOn_tsum hu hb
  exact fun v hv => Finset.tendsto_Icc_neg.eventually (hh v hv)

end HarperSquare.Preprint

