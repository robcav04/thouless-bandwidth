import HarperSquare.Core
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Sequences

noncomputable section
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
namespace HarperSquare.ProveFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def diskLift (R : ℝ) (f : ball (0:ℂ) R → E) (z : ℂ) : E := by
  classical
  exact if h : z ∈ ball (0:ℂ) R then f ⟨z,h⟩ else 0

theorem diskLift_apply (R : ℝ) (f : ball (0:ℂ) R → E) (z : ball (0:ℂ) R) :
    diskLift R f z = f z := by simp [diskLift,z.property]

theorem disk_holomorphic_closed (R : ℝ) :
    IsClosed {f : ball (0:ℂ) R →ᵇ E | DifferentiableOn ℂ (diskLift R f) (ball 0 R)} := by
  apply isSeqClosed_iff_isClosed.mp
  intro F f hF hlim
  have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  have hu' : TendstoUniformlyOn (fun n => diskLift R (F n)) (diskLift R f) atTop (ball 0 R) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn z hz
    simpa only [diskLift, dif_pos hz] using hn ⟨z,hz⟩
  exact hu'.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hF) isOpen_ball

/-- The primitive on a time disk used in the local holomorphic ODE step of
Lemma 6.4(i). The mean-value bound keeps it in the coordinate ball. -/
theorem disk_bounded_primitive (R : ℝ) (hR : 0 < R) (p : E) (M : ℝ) (hM : 0 ≤ M)
    (f : ℂ → E) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hb : ∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ M) :
    ∃ g : ball (0:ℂ) R →ᵇ E,
      g ⟨0,mem_ball_self hR⟩ = p ∧
      (∀ z ∈ ball (0:ℂ) R, HasDerivAt (diskLift R g) (f z) z) ∧
      (∀ z : ball (0:ℂ) R, ‖g z-p‖ ≤ M*R) := by
  obtain ⟨g,hg0,hg⟩ := hf.isExactOn_ball.with_val_at 0 p
  have hgB (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : ‖g z-p‖ ≤ M*R := by
    have h := (convex_ball (0:ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hg z hz).hasDerivWithinAt) hb (mem_ball_self hR) hz
    rw [hg0,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_of_lt (by simpa using hz)) hM)
  have hc : Continuous (fun z : ball (0:ℂ) R => g z) :=
    continuousOn_iff_continuous_restrict.mp (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
  have hn (z : ball (0:ℂ) R) : ‖g z‖ ≤ ‖p‖+M*R := by
    have := norm_add_le (g z-p) p
    rw [sub_add_cancel] at this
    linarith [hgB z z.property]
  let G : ball (0:ℂ) R →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : ball (0:ℂ) R => g z) hc (‖p‖+M*R) hn
  refine ⟨G,hg0,?_,fun z => hgB z z.property⟩
  intro z hz
  apply (hg z hz).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hz] with t ht
  simp only [diskLift,dif_pos ht,G,BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- Supremum estimate between normalized primitives. -/
theorem disk_primitive_dist (R : ℝ) (hR : 0 < R)
    (g h : ball (0:ℂ) R →ᵇ E) (f f' : ℂ → E) (B : ℝ) (hB : 0 ≤ B)
    (hzero : g ⟨0,mem_ball_self hR⟩ = h ⟨0,mem_ball_self hR⟩)
    (hg : ∀ z ∈ ball (0:ℂ) R, HasDerivAt (diskLift R g) (f z) z)
    (hh : ∀ z ∈ ball (0:ℂ) R, HasDerivAt (diskLift R h) (f' z) z)
    (hb : ∀ z ∈ ball (0:ℂ) R, ‖f z-f' z‖ ≤ B) : dist g h ≤ B*R := by
  apply (BoundedContinuousFunction.dist_le (mul_nonneg hB hR.le)).mpr
  intro z
  have hmv := (convex_ball (0:ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hg z hz).sub (hh z hz)).hasDerivWithinAt) hb
    (mem_ball_self hR) z.property
  have h0 : diskLift R g 0-diskLift R h 0 = 0 := by
    simpa only [diskLift,dif_pos (mem_ball_self hR)] using sub_eq_zero.mpr hzero
  simp only [Pi.sub_apply,h0,sub_zero,diskLift_apply] at hmv
  rw [dist_eq_norm]
  exact hmv.trans (mul_le_mul_of_nonneg_left
    (le_of_lt (by simpa only [mem_ball,dist_eq_norm,sub_zero] using z.property)) hB)





/-- Uniform holomorphic local existence in an ambient coordinate ball. This
is the analytic ODE input to the finite chart shrinking in Lemma 6.4(i). -/
theorem complex_ode_disk (p₀ p : E) (r R M : ℝ) (K : ℝ≥0)
    (hr : 0 < r) (hR : 0 < R) (hM : 0 ≤ M)
    (hp : ‖p-p₀‖ ≤ r/2) (hRM : M*R ≤ r/2) (hRK : R*(K:ℝ) < 1)
    (V : E → E) (hV : AnalyticOnNhd ℂ V (closedBall p₀ r))
    (hL : LipschitzOnWith K V (closedBall p₀ r))
    (hB : ∀ y ∈ closedBall p₀ r, ‖V y‖ ≤ M) :
    ∃ α : ℂ → E, α 0 = p ∧
      (∀ t ∈ ball (0:ℂ) R, HasDerivAt α (V (α t)) t) ∧
      (∀ t ∈ ball (0:ℂ) R, ‖α t-p‖ ≤ M*R) := by
  classical
  let S : Set (ball (0:ℂ) R →ᵇ E) :=
    {f | DifferentiableOn ℂ (diskLift R f) (ball 0 R) ∧ ∀ z, ‖f z-p₀‖ ≤ r}
  have hS : IsClosed S := by
    have hbound : IsClosed {f : ball (0:ℂ) R →ᵇ E | ∀ z, ‖f z-p₀‖ ≤ r} := by
      have he (z : ball (0:ℂ) R) : Continuous (fun f : ball (0:ℂ) R →ᵇ E => ‖f z-p₀‖) := by
        exact ((continuous_eval_const z).sub continuous_const).norm
      have heq : {f : ball (0:ℂ) R →ᵇ E | ∀ z, ‖f z-p₀‖ ≤ r} =
          ⋂ z : ball (0:ℂ) R, {f | ‖f z-p₀‖ ≤ r} := by
        ext f
        simp only [mem_iInter,mem_setOf_eq]
      rw [heq]
      exact isClosed_iInter (fun z => isClosed_le (he z) (continuous_const (y := r)))
    exact (disk_holomorphic_closed R).inter hbound
  letI : CompleteSpace S := hS.completeSpace_coe
  have hpr : ‖p-p₀‖ ≤ r := hp.trans (by linarith)
  have hconst : (BoundedContinuousFunction.const (ball (0:ℂ) R) p) ∈ S := by
    refine ⟨?_,fun _ => hpr⟩
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply (differentiableAt_const p).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    simp [diskLift,ht]
  have hP (f : S) : ∃ g : S,
      g.val ⟨0,mem_ball_self hR⟩ = p ∧
      (∀ t ∈ ball (0:ℂ) R, HasDerivAt (diskLift R g.val) (V (diskLift R f.val t)) t) ∧
      (∀ z : ball (0:ℂ) R, ‖g.val z-p‖ ≤ M*R) := by
    have hfmem (t : ℂ) (ht : t ∈ ball (0:ℂ) R) : diskLift R f.val t ∈ closedBall p₀ r := by
      simpa only [mem_closedBall,dist_eq_norm,diskLift,dif_pos ht] using f.property.2 ⟨t,ht⟩
    have hdiff : DifferentiableOn ℂ (fun t => V (diskLift R f.val t)) (ball 0 R) := by
      intro t ht
      exact (hV _ (hfmem t ht)).differentiableAt.comp_differentiableWithinAt t (f.property.1 t ht)
    obtain ⟨g,hg0,hg,hgb⟩ := disk_bounded_primitive R hR p M hM _ hdiff
      (fun t ht => hB _ (hfmem t ht))
    refine ⟨⟨g,?_,?_⟩,hg0,hg,hgb⟩
    · intro t ht
      exact (hg t ht).differentiableAt.differentiableWithinAt
    · intro z
      have hh := norm_add_le (g z-p) (p-p₀)
      rw [sub_add_sub_cancel] at hh
      linarith [hgb z]
  choose P hP0 hPD hPB using hP
  have hc : ContractingWith ⟨R*(K:ℝ),mul_nonneg hR.le K.coe_nonneg⟩ P := by
    refine ⟨hRK,LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    change dist (P f).val (P g).val ≤ R*(K:ℝ)*dist f.val g.val
    have he := disk_primitive_dist R hR (P f).val (P g).val _ _
      ((K:ℝ)*dist f.val g.val) (mul_nonneg K.coe_nonneg dist_nonneg)
      ((hP0 f).trans (hP0 g).symm) (hPD f) (hPD g) ?_
    · simpa only [mul_assoc,mul_left_comm,mul_comm] using he
    · intro t ht
      have hfmem : f.val ⟨t,ht⟩ ∈ closedBall p₀ r := by
        simpa only [mem_closedBall,dist_eq_norm] using f.property.2 ⟨t,ht⟩
      have hgmem : g.val ⟨t,ht⟩ ∈ closedBall p₀ r := by
        simpa only [mem_closedBall,dist_eq_norm] using g.property.2 ⟨t,ht⟩
      simpa only [dist_eq_norm,diskLift,dif_pos ht] using
        (hL.dist_le_mul _ hfmem _ hgmem).trans
          (mul_le_mul_of_nonneg_left
            (BoundedContinuousFunction.dist_coe_le_dist (f := f.val) (g := g.val)
              (⟨t,ht⟩ : ball (0:ℂ) R)) K.coe_nonneg)
  letI : Nonempty S := ⟨⟨_,hconst⟩⟩
  let a := hc.fixedPoint P
  have ha : P a = a := hc.fixedPoint_isFixedPt
  refine ⟨diskLift R a.val,?_,?_,?_⟩
  · have h := hP0 a
    rw [ha] at h
    simpa only [diskLift,dif_pos (mem_ball_self hR)] using h
  · intro t ht
    have h := hPD a t ht
    rw [ha] at h
    exact h
  · intro t ht
    have h := hPB a ⟨t,ht⟩
    rw [ha] at h
    simpa only [diskLift,dif_pos ht] using h

end HarperSquare.ProveFlow

