import HarperSquare.Core
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Function.Iterate

/-! Lemma 6.4(i): subdivision of a uniform local complex-time disk.
Dyadic refinement is the straight-path subdivision; commutation of two small
steps is the small-parallelogram homotopy in the printed proof. -/
noncomputable section
open Filter Set Function
open scoped Topology
namespace HarperSquare.ProveFlow

structure UniformLocalComplexFlow (X : Type*) [TopologicalSpace X] where
  radius : ℝ
  positive : 0 < radius
  act : ℂ → X → X
  zero : ∀ p, act 0 p = p
  add : ∀ s t, ‖s‖+‖t‖ < radius → ∀ p, act (s+t) p = act s (act t p)
  continuous : ContinuousOn (fun a : ℂ × X => act a.1 a.2) {a | ‖a.1‖ < radius}

namespace UniformLocalComplexFlow
variable {X : Type*} [TopologicalSpace X] (F : UniformLocalComplexFlow X)

def stage (n : ℕ) (t : ℂ) : X → X := (F.act (t/(2:ℂ)^n))^[(2:ℕ)^n]

theorem half_norm (t : ℂ) : ‖t/2‖ = ‖t‖/2 := by simp

theorem double_step (t : ℂ) (ht : ‖t‖ < F.radius) :
    F.act t = (F.act (t/2))^[2] := by
  funext p
  have hsmall : ‖t/2‖+‖t/2‖ < F.radius := by simp only [half_norm]; linarith
  have he := F.add (t/2) (t/2) hsmall p
  rw [show t/2+t/2 = t by ring] at he
  simpa only [iterate_succ_apply,iterate_zero_apply] using he

theorem stage_succ (n : ℕ) (t : ℂ) (ht : ‖t/(2:ℂ)^n‖ < F.radius) :
    F.stage (n+1) t = F.stage n t := by
  have hhalf : t/(2:ℂ)^(n+1) = (t/(2:ℂ)^n)/2 := by
    rw [pow_succ,div_mul_eq_div_div]
  unfold stage
  rw [hhalf,pow_succ',iterate_mul,← F.double_step _ ht]

theorem small_succ (n : ℕ) (t : ℂ) (ht : ‖t/(2:ℂ)^n‖ < F.radius) :
    ‖t/(2:ℂ)^(n+1)‖ < F.radius := by
  rw [pow_succ,div_mul_eq_div_div,half_norm]
  linarith [norm_nonneg (t/(2:ℂ)^n)]

theorem small_mono {n m : ℕ} (hnm : n ≤ m) (t : ℂ)
    (ht : ‖t/(2:ℂ)^n‖ < F.radius) : ‖t/(2:ℂ)^m‖ < F.radius := by
  induction m, hnm using Nat.le_induction with
  | base => exact ht
  | succ m _ ih => exact F.small_succ m t ih

theorem stage_refinement {n m : ℕ} (hnm : n ≤ m) (t : ℂ)
    (ht : ‖t/(2:ℂ)^n‖ < F.radius) : F.stage m t = F.stage n t := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => rw [F.stage_succ m t (F.small_mono hnm t ht),ih]

theorem exists_small (t : ℂ) : ∃ n : ℕ, ‖t/(2:ℂ)^n‖ < F.radius := by
  have hp : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hl : Tendsto (fun n : ℕ => ‖t‖/(2:ℝ)^n) atTop (𝓝 (0:ℝ)) := hp.const_div_atTop _
  obtain ⟨n,hn⟩ := (hl.eventually (Iio_mem_nhds F.positive)).exists
  exact ⟨n,by simpa [norm_div,norm_pow] using hn⟩

def depth (t : ℂ) : ℕ := Nat.find (F.exists_small t)

theorem depth_small (t : ℂ) : ‖t/(2:ℂ)^(F.depth t)‖ < F.radius :=
  Nat.find_spec (F.exists_small t)

def globalAct (t : ℂ) : X → X := F.stage (F.depth t) t

/-- Independence of the dyadic subdivision, by common refinement. -/
theorem global_eq_stage (n : ℕ) (t : ℂ) (ht : ‖t/(2:ℂ)^n‖ < F.radius) :
    F.globalAct t = F.stage n t := by
  exact (F.stage_refinement (Nat.le_max_left (F.depth t) n) t (F.depth_small t)).symm.trans
    (F.stage_refinement (Nat.le_max_right (F.depth t) n) t ht)

theorem global_zero (p : X) : F.globalAct 0 p = p := by
  rw [F.global_eq_stage 0 0 (by simpa using F.positive)]
  simp [stage,F.zero]

theorem exists_small_sum (s t : ℂ) :
    ∃ n : ℕ, ‖s/(2:ℂ)^n‖+‖t/(2:ℂ)^n‖ < F.radius := by
  have hp : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hs : Tendsto (fun n : ℕ => ‖s/(2:ℂ)^n‖) atTop (𝓝 (0:ℝ)) := by
    simpa [norm_div,norm_pow] using hp.const_div_atTop ‖s‖
  have ht : Tendsto (fun n : ℕ => ‖t/(2:ℂ)^n‖) atTop (𝓝 (0:ℝ)) := by
    simpa [norm_div,norm_pow] using hp.const_div_atTop ‖t‖
  exact (show ∀ᶠ n in atTop, ‖s/(2:ℂ)^n‖+‖t/(2:ℂ)^n‖ < F.radius from
    (by simpa using (hs.add ht).eventually (Iio_mem_nhds
      (by simpa using F.positive : (0:ℝ)+0 < F.radius)))).exists

/-- Each small parallelogram contracts by the local addition law; refining
both time paths to the same stage gives addition for arbitrary times. -/
theorem global_add (s t : ℂ) (p : X) :
    F.globalAct (s+t) p = F.globalAct s (F.globalAct t p) := by
  obtain ⟨n,hn⟩ := F.exists_small_sum s t
  have hs : ‖s/(2:ℂ)^n‖ < F.radius := lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) hn
  have ht : ‖t/(2:ℂ)^n‖ < F.radius := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hn
  have hst : ‖(s+t)/(2:ℂ)^n‖ < F.radius := by
    rw [add_div]
    exact (norm_add_le _ _).trans_lt hn
  have hrow : F.act ((s+t)/(2:ℂ)^n) = F.act (s/(2:ℂ)^n) ∘ F.act (t/(2:ℂ)^n) := by
    funext p
    rw [add_div]
    exact F.add _ _ hn p
  have hcomm : Function.Commute (F.act (s/(2:ℂ)^n)) (F.act (t/(2:ℂ)^n)) := by
    intro p
    rw [← F.add _ _ hn, ← F.add _ _ (by linarith : ‖t/(2:ℂ)^n‖+‖s/(2:ℂ)^n‖ < F.radius)]
    rw [add_comm]
  rw [F.global_eq_stage n (s+t) hst,F.global_eq_stage n s hs,F.global_eq_stage n t ht]
  simp only [stage,hrow,hcomm.comp_iterate,Function.comp_apply]

theorem continuousAt_stage (n : ℕ) (t : ℂ) (p : X) (ht : ‖t/(2:ℂ)^n‖ < F.radius) :
    ContinuousAt (fun a : ℂ × X => F.stage n a.1 a.2) (t,p) := by
  have hopen : IsOpen {a : ℂ × X | ‖a.1‖ < F.radius} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hi (k : ℕ) : ContinuousAt
      (fun a : ℂ × X => (F.act (a.1/(2:ℂ)^n))^[k] a.2) (t,p) := by
    induction k with
    | zero => exact continuous_snd.continuousAt
    | succ k ih =>
      have hF : ContinuousAt (fun a : ℂ × X => F.act a.1 a.2)
          (t/(2:ℂ)^n,(F.act (t/(2:ℂ)^n))^[k] p) := F.continuous.continuousAt
        (hopen.mem_nhds (show ‖(t/(2:ℂ)^n,(F.act (t/(2:ℂ)^n))^[k] p).1‖ < F.radius from ht))
      have hpair : ContinuousAt
          (fun a : ℂ × X => (a.1/(2:ℂ)^n,(F.act (a.1/(2:ℂ)^n))^[k] a.2)) (t,p) :=
        (continuous_fst.continuousAt.div_const _).prodMk ih
      simpa only [Function.comp_def,iterate_succ_apply'] using
        hF.comp (f := fun a : ℂ × X => (a.1/(2:ℂ)^n,(F.act (a.1/(2:ℂ)^n))^[k] a.2)) hpair
  exact hi ((2:ℕ)^n)

theorem global_continuous : Continuous (fun a : ℂ × X => F.globalAct a.1 a.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,p⟩
  let n := F.depth t
  have ht : ‖t/(2:ℂ)^n‖ < F.radius := F.depth_small t
  have hnear : ∀ᶠ a : ℂ × X in 𝓝 (t,p), ‖a.1/(2:ℂ)^n‖ < F.radius :=
    (continuous_fst.continuousAt.div_const _).norm.eventually (Iio_mem_nhds ht)
  have heq : (fun a : ℂ × X => F.globalAct a.1 a.2) =ᶠ[𝓝 (t,p)]
      (fun a => F.stage n a.1 a.2) := by
    filter_upwards [hnear] with a ha
    exact congrFun (F.global_eq_stage n a.1 ha) a.2
  exact (F.continuousAt_stage n t p ht).congr_of_eventuallyEq heq

theorem global_germ (p : X) :
    (fun t => F.globalAct t p) =ᶠ[𝓝 (0:ℂ)] (fun t => F.act t p) := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) F.positive] with t ht
  have hsmall : ‖t/(2:ℂ)^0‖ < F.radius := by simpa using ht
  rw [F.global_eq_stage 0 t hsmall]
  simp [stage]

end UniformLocalComplexFlow
end HarperSquare.ProveFlow
