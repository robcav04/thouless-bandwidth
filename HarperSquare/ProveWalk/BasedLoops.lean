import HarperSquare.ProveWalk.FlowSubdivision

/-! Proposition 6.5, Steps 2--3: close a balanced finite
collection of image paths at one physical base point. Connector times
cancel under the endpoint permutation. Only the total time is then
tested for being a real return time. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace HarperSquare.ProveWalk

lemma flow_equal_times_return {X : Type*} [TopologicalSpace X]
    (Φ : Preprint.GlobalComplexFlow X) (b : X) (s t : ℂ)
    (he : Φ.act s b = Φ.act t b) : Φ.act (s-t) b = b := by
  calc
    Φ.act (s-t) b = Φ.act (-t) (Φ.act s b) := by rw [← Φ.add]; congr 1; ring
    _ = Φ.act (-t) (Φ.act t b) := by rw [he]
    _ = b := by rw [← Φ.add,neg_add_cancel,Φ.zero]

lemma flow_sum_returns {X ι : Type*} [TopologicalSpace X]
    (Φ : Preprint.GlobalComplexFlow X) (b : X) (s : Finset ι) (t : ι → ℂ)
    (h : ∀ i ∈ s, Φ.act (t i) b = b) : Φ.act (∑ i ∈ s, t i) b = b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.zero b
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Φ.add,ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),
      h i (Finset.mem_insert_self _ _)]

lemma based_image_paths_return {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (Φ : Preprint.GlobalComplexFlow X) (b : X) (vertices : ι → X)
    (times connectors : ι → ℂ) (π : Equiv.Perm ι)
    (hconnect : ∀ i, Φ.act (connectors i) b = vertices i)
    (hedge : ∀ i, Φ.act (times i) (vertices i) = vertices (π i)) :
    Φ.act (∑ i, times i) b = b := by
  have hreturn : ∀ i, Φ.act (times i+connectors i-connectors (π i)) b = b := by
    intro i
    apply flow_equal_times_return Φ b
    rw [Φ.add,hconnect,hedge,hconnect]
  have hs := flow_sum_returns Φ b Finset.univ
    (fun i => times i+connectors i-connectors (π i)) (fun i _ => hreturn i)
  have hsum : (∑ i, (times i+connectors i-connectors (π i))) = ∑ i, times i := by
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp π connectors]
    ring
  rwa [hsum] at hs

lemma based_balanced_paths_return {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (Φ : Preprint.GlobalComplexFlow X) (b : X) (start finish : ι → X)
    (times : ι → ℂ) (connector : X → ℂ)
    (hstart : ∀ i, Φ.act (connector (start i)) b = start i)
    (hfinish : ∀ i, Φ.act (connector (finish i)) b = finish i)
    (hedge : ∀ i, Φ.act (times i) (start i) = finish i)
    (hbalanced : (∑ i, connector (start i)) = ∑ i, connector (finish i)) :
    Φ.act (∑ i, times i) b = b := by
  have hreturn : ∀ i, Φ.act (times i+connector (start i)-connector (finish i)) b = b := by
    intro i
    apply flow_equal_times_return Φ b
    rw [Φ.add,hstart,hedge,hfinish]
  have hs := flow_sum_returns Φ b Finset.univ
    (fun i => times i+connector (start i)-connector (finish i)) (fun i _ => hreturn i)
  have hsum : (∑ i, (times i+connector (start i)-connector (finish i))) = ∑ i, times i := by
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hbalanced]
    ring
  rwa [hsum] at hs

end HarperSquare.ProveWalk
