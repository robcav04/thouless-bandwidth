import HarperSquare.ProveWalk.QuarticTimeCharts

/-! Lemma 6.4(ii): the second affine quartic chart has
the opposite velocity sign. Negating the elapsed-time coordinate
gives its actual local time chart, with the same dual normalization. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

lemma squareVelocity_false (x : ℝ) (p : TimePair) :
    Preprint.squareVelocity x false p = -Preprint.squareVelocity x true p := by
  apply Prod.ext <;> dsimp [Preprint.squareVelocity] <;> ring

def SquareTimeChart.opposite {x : ℝ} (C : SquareTimeChart x true) : SquareTimeChart x false := by
  let h : ℂ ≃ₜ ℂ := {
    toFun := fun z => -z
    invFun := fun z => -z
    left_inv := neg_neg
    right_inv := neg_neg
    continuous_toFun := continuous_neg
    continuous_invFun := continuous_neg }
  let e := C.chart.trans h.toOpenPartialHomeomorph
  refine {
    chart := e
    time := fun p => -C.time p
    represents := ?_
    analytic := ?_
    dual := ?_
    inverse_velocity := ?_ }
  · intro q hq
    change -C.chart q = -C.time q.val
    rw [C.represents q hq.1]
  · intro q hq
    exact (C.analytic q hq.1).neg
  · intro q hq
    have hD := (C.analytic q hq.1).differentiableAt.hasFDerivAt.neg
    change HasFDerivAt (fun p => -C.time p) _ q.val at hD
    rw [hD.fderiv]
    change -(fderiv ℂ C.time q.val (Preprint.squareVelocity x false q.val)) = 1
    rw [squareVelocity_false,map_neg,neg_neg]
    exact C.dual q hq.1
  · intro t ht
    have ht' : -t ∈ C.chart.target := ht.2
    have hneg : HasDerivAt (fun s : ℂ => -s) (-1:ℂ) t := by
      simpa only [Pi.neg_apply,id_eq] using! (hasDerivAt_id t).neg
    have hd := (C.inverse_velocity (-t) ht').scomp t hneg
    change HasDerivAt (fun s : ℂ => (C.chart.symm (-s)).val)
      (Preprint.squareVelocity x false (C.chart.symm (-t)).val) t
    rw [squareVelocity_false]
    simpa only [neg_one_smul,Function.comp_def] using! hd

lemma SquareTimeChart.mem_opposite_source {x : ℝ} (C : SquareTimeChart x true)
    (p : Preprint.SquarePatch x) (hp : p ∈ C.chart.source) : p ∈ C.opposite.chart.source := by
  exact ⟨hp,trivial⟩

end HarperSquare.ProveWalk
