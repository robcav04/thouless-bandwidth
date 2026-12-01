import HarperSquare.ProveFlow.GermCharts

noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace HarperSquare.ProveFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The local analytic ODE input used in Proposition 7.2, Step 3. It is the
same bounded primitive/contraction construction as Lemma 6.4(i). -/
theorem complex_ode_local_exists (V : E → E) (a : E) (hV : AnalyticAt ℂ V a)
    (U : Set E) (hU : U ∈ 𝓝 a) :
    ∃ α : ℂ → E, α 0 = a ∧
      ∀ᶠ t in 𝓝 (0:ℂ), α t ∈ U ∧ HasDerivAt α (V (α t)) t := by
  obtain ⟨K,S,hS,hL⟩ := (hV.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hN : U ∩ {y | AnalyticAt ℂ V y} ∩ S ∈ 𝓝 a :=
    inter_mem (inter_mem hU hV.eventually_analyticAt) hS
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hN
  let r : ℝ := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : closedBall a r ⊆ U ∩ {y | AnalyticAt ℂ V y} ∩ S := by
    intro y hy
    apply hεsub
    rw [mem_ball]
    have hyd : dist y a ≤ r := mem_closedBall.mp hy
    have hre : r < ε := by dsimp [r]; linarith
    exact hyd.trans_lt hre
  have hLr : LipschitzOnWith K V (closedBall a r) := hL.mono (fun y hy => (hsub hy).2)
  let M : ℝ := ‖V a‖+(K:ℝ)*r
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB (y) (hy : y ∈ closedBall a r) : ‖V y‖ ≤ M := by
    have hdiff := hLr.dist_le_mul y hy a (mem_closedBall_self hr.le)
    rw [dist_eq_norm,dist_eq_norm] at hdiff
    have htri := norm_add_le (V y-V a) (V a)
    rw [sub_add_cancel] at htri
    have hd : ‖y-a‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hy
    have hm : (K:ℝ)*‖y-a‖ ≤ (K:ℝ)*r := mul_le_mul_of_nonneg_left hd K.coe_nonneg
    dsimp only [M]
    linarith
  let R : ℝ := min (r/(2*(M+1))) (1/(2*((K:ℝ)+1)))
  have hR : 0 < R := by dsimp [R]; positivity
  have hRM : M*R ≤ r/2 := by
    have hbound : R*(2*(M+1)) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    nlinarith
  have hRK : R*(K:ℝ) < 1 := by
    have hbound : R*(2*((K:ℝ)+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  obtain ⟨α,hα0,hαD,hαb⟩ := complex_ode_disk a a r R M K hr hR hM
    (by simp; positivity) hRM hRK V (fun y hy => (hsub hy).1.2) hLr hB
  have hmem (t : ℂ) (ht : t ∈ ball (0:ℂ) R) : α t ∈ closedBall a r := by
    rw [mem_closedBall,dist_eq_norm]
    exact (hαb t ht).trans (hRM.trans (by linarith))
  refine ⟨α,hα0,?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) hR] with t ht
  exact ⟨(hsub (hmem t ht)).1.1,hαD t ht⟩

def pairCoordinates : (Fin 2 → ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  (LinearEquiv.finTwoArrow ℂ ℂ).toContinuousLinearEquiv

def tripleCoordinates : (Fin 3 → ℂ) ≃L[ℂ] (ℂ × ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 0,v 1,v 2)
      invFun := fun p => ![p.1,p.2.1,p.2.2]
      left_inv := by intro v; ext i; fin_cases i <;> rfl
      right_inv := by intro p; rfl
      map_add' := by intro v w; rfl
      map_smul' := by intro a v; rfl }

def germChartOfLocalSolutions {X : Type*} [TopologicalSpace X] (n : ℕ)
    (e : (Fin n → ℂ) ≃L[ℂ] E) (U : Set X) (hU : IsOpen U) (c : X → E)
    (hc : Topology.IsEmbedding (fun p : U => c p))
    (A : Set E) (hA : IsOpen A) (him : c '' U ⊆ A) (V : E → E)
    (hV : AnalyticOnNhd ℂ V A)
    (hsol : ∀ p ∈ U, ∃ a : ℂ → X, a 0 = p ∧
      ∀ᶠ t in 𝓝 (0:ℂ), a t ∈ U ∧ HasDerivAt (fun s => c (a s)) (V (c (a t))) t) :
    GermChart X := by
  classical
  choose a ha0 ha using hsol
  let F : ℂ → X → X := fun t p => if hp : p ∈ U then a p hp t else p
  have hF (p : X) (hp : p ∈ U) :
      F 0 p = p ∧ ∀ᶠ t in 𝓝 (0:ℂ), F t p ∈ U ∧
        HasDerivAt (fun s => e.symm (c (F s p))) (e.symm (V (c (F t p)))) t := by
    simp only [F,dif_pos hp]
    refine ⟨ha0 p hp,?_⟩
    filter_upwards [ha p hp] with t ht
    exact ⟨ht.1,e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht.2⟩
  refine
    { dim := n
      source := U
      source_open := hU
      coord := fun p => e.symm (c p)
      embedding := e.symm.toHomeomorph.isEmbedding.comp hc
      ambient := e ⁻¹' A
      ambient_open := hA.preimage e.continuous
      image := ?_
      field := fun y => e.symm (V (e y))
      holomorphic := ?_
      localFlow := F
      local_spec := ?_ }
  · rintro y ⟨p,hp,rfl⟩
    change e (e.symm (c p)) ∈ A
    rw [e.apply_symm_apply]
    exact him ⟨p,hp,rfl⟩
  · intro y hy
    exact (e.symm.toContinuousLinearMap.analyticAt _).comp
      ((hV (e y) hy).comp (e.toContinuousLinearMap.analyticAt y))
  · intro p hp
    obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff_ball.mp (hF p hp).2
    refine ⟨ε,hε,?_,(hF p hp).1,?_,trivial⟩
    · intro t ht
      exact (hball t (by simpa only [mem_ball,dist_eq_norm,sub_zero] using ht)).1
    · intro t ht
      simpa only [e.apply_symm_apply] using
        (hball t (by simpa only [mem_ball,dist_eq_norm,sub_zero] using ht)).2

end HarperSquare.ProveFlow
