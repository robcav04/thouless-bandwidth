import HarperSquare.ProveWalk.CircuitSigns

/-! Proposition 7.3 Step 3: a q-turn increasing circuit
visits every increasing branch exactly once. The resulting signed-speed
sum is precisely the scan, including stops by continuity. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma PhysicalCircuitData.positive_rank_image {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (m : Fin (2*f.q)) (hp : ∀ k, 0 < C.speed m k) (k : ℝ) :
    Finset.univ.image (fun i : Fin f.q => (Preprint.rankMonodromy f)^[i.val] m) =
      Finset.univ.filter (fun j => 0 < C.speed j k) := by
  classical
  have hsub : Finset.univ.image (fun i : Fin f.q => (Preprint.rankMonodromy f)^[i.val] m) ⊆
      Finset.univ.filter (fun j => 0 < C.speed j k) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [← (C.turn_iterate m i.val k).2]
    exact hp _
  apply Finset.eq_of_subset_of_card_le hsub
  rw [(C.scan k).1,Finset.card_image_of_injective _ (C.rank_turns_injective m)]
  simp

lemma PhysicalCircuitData.positive_rank_sum {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (m : Fin (2*f.q)) (hp : ∀ k, 0 < C.speed m k) (k : ℝ) (F : Fin (2*f.q) → ℝ) :
    (∑ i : Fin f.q, F ((Preprint.rankMonodromy f)^[i.val] m)) =
      ∑ j ∈ Finset.univ.filter (fun j => 0 < C.speed j k), F j := by
  classical
  rw [← C.positive_rank_image m hp k,Finset.sum_image]
  exact fun i _ j _ he => C.rank_turns_injective m he

lemma PhysicalCircuitData.scan_rank_sum_running {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (hp : ∀ k, 0 < C.speed m k)
    (k : ℝ) (hk : Real.sin k ≠ 0) :
    R f k (4*x) = ∑ i : Fin f.q, C.speed ((Preprint.rankMonodromy f)^[i.val] m) k := by
  classical
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  rw [prop7_positive_time f k (4*x) hk ht,(C.running k hk).2.1,Finset.filter_image]
  rw [Finset.sum_image]
  · have he (j : Fin (2*f.q)) : elapsedSlope f k (C.z j k) = C.speed j k := (C.running k hk).2.2 j |>.symm
    simp_rw [he]
    exact (C.positive_rank_sum m hp k (fun j => C.speed j k)).symm
  · exact fun i _ j _ he => (C.running k hk).1 he

lemma PhysicalCircuitData.scan_rank_sum {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (hp : ∀ k, 0 < C.speed m k) :
    ∀ k : ℝ, R f k (4*x) = ∑ i : Fin f.q, C.speed ((Preprint.rankMonodromy f)^[i.val] m) k := by
  have hdense : Dense {k : ℝ | Real.sin k ≠ 0} := by
    have hc : {k : ℝ | Real.sin k = 0}.Countable := by
      have he : {k : ℝ | Real.sin k = 0} = range (fun n : ℤ => (n:ℝ)*Real.pi) := by
        ext k
        exact Real.sin_eq_zero_iff
      rw [he]
      exact countable_range _
    exact hc.dense_compl ℝ
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  have hR : Continuous (fun k : ℝ => R f k (4*x)) := by
    apply continuous_iff_continuousAt.mpr
    intro k
    exact ContinuousAt.comp (f := fun r : ℝ => (r,4*x))
      (g := fun p : ℝ × ℝ => R f p.1 p.2) (x := k)
      (prop7_density_analytic f k (4*x) ht).continuousAt
      (continuousAt_id.prodMk continuousAt_const)
  have hsum : Continuous (fun k : ℝ => ∑ i : Fin f.q, C.speed ((Preprint.rankMonodromy f)^[i.val] m) k) := by
    apply continuous_finset_sum
    intro i hi
    exact continuous_iff_continuousAt.mpr (fun k => (C.charts _ k).2.1.continuousAt)
  exact congrFun (Continuous.ext_on hdense hR hsum (fun k hk => C.scan_rank_sum_running hx m hp k hk))

end HarperSquare.ProveWalk
