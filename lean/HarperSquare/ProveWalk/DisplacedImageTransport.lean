import HarperSquare.ProveWalk.DisplacedNodeTurn
import HarperSquare.ProveWalk.SignedNodeTransport
import HarperSquare.ProveWalk.PieceTimeSum

/-! Proposition 6.5, Steps 2--3: the actual image paths
on the original displaced momentum subdivision, with both signs
and every node multiplicity, have total elapsed time 2q T(x). -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma DisplacedNodeTurn.piece_mem_turn {f : Flux} {x : ℝ} (T : DisplacedNodeTurn f x)
    (i : Fin T.pieces) (k : ℝ) (hk : k ∈ Icc (T.subdivision i.castSucc) (T.subdivision i.succ)) :
    k ∈ Icc 0 (2*Real.pi) :=
  ⟨(T.in_turn i.castSucc).1.trans hk.1,hk.2.trans (T.in_turn i.succ).2⟩

lemma DisplacedNodeTurn.strip_at {f : Flux} {x : ℝ} (T : DisplacedNodeTurn f x)
    (k : ℝ) (hk : k ∈ Icc 0 (2*Real.pi)) :
    (k:ℂ)+T.height*Complex.I ∈ branchStripInterior T.strip :=
  shifted_source_mem_strip T.strip T.height k (by simpa only [abs_of_pos T.height_pos] using T.height_lt) hk

def DisplacedNodeTurn.imageRate {f : Flux} {x : ℝ} (T : DisplacedNodeTurn f x)
    (hx : 0 < |x| ∧ |x| < 1) (i : Fin T.pieces)
    (r : Fin f.q × (Fin (2*f.q-1) × Bool)) : ℝ → ℂ :=
  signedNodeRate hx T.strip r.1 T.height (T.a i r.1) (T.b i r.1) r.2

def DisplacedNodeTurn.imagePath {f : Flux} {x : ℝ} (T : DisplacedNodeTurn f x)
    (i : Fin T.pieces) (r : Fin f.q × (Fin (2*f.q-1) × Bool)) : ℝ → Preprint.SquareCurve x :=
  signedNodePath T.strip r.1 T.height (T.a i r.1) (T.b i r.1) r.2

lemma DisplacedNodeTurn.image_rate_continuous {f : Flux} {x : ℝ} (T : DisplacedNodeTurn f x)
    (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1)
    (hmap : Continuous (Preprint.squarePatchMap x true))
    (i : Fin T.pieces) (r : Fin f.q × (Fin (2*f.q-1) × Bool)) :
    ContinuousOn (T.imageRate hx i r) (Icc (T.subdivision i.castSucc) (T.subdivision i.succ)) := by
  intro k hk
  exact (signed_node_rate_continuousAt T.strip ht hx r.1 T.height k
    (T.strip_at k (T.piece_mem_turn i k hk)) T.height_pos.ne' (T.node i r.1) (T.a i r.1) (T.b i r.1)
    (T.packet i r.1 k hk) r.2 hmap).continuousWithinAt

lemma DisplacedNodeTurn.image_advance {f : Flux} {x : ℝ} (T : DisplacedNodeTurn f x)
    [T2Space (Preprint.SquareCurve x)] [Nontrivial (Preprint.SquareCurve x)]
    (M : SquareFlowModel x) (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1)
    (hmap : Continuous (Preprint.squarePatchMap x true))
    (i : Fin T.pieces) (r : Fin f.q × (Fin (2*f.q-1) × Bool)) :
    M.flow.act (∫ s in T.subdivision i.castSucc..T.subdivision i.succ, T.imageRate hx i r s)
      (T.imagePath i r (T.subdivision i.castSucc)) = T.imagePath i r (T.subdivision i.succ) :=
  signed_node_advance M T.strip ht hx r.1 T.height T.height_pos.ne'
    (T.subdivision i.castSucc) (T.subdivision i.succ) (T.monotone (by change i.val ≤ i.val+1; omega))
    (fun k hk => T.strip_at k (T.piece_mem_turn i k hk))
    (T.node i r.1) (T.a i r.1) (T.b i r.1) (T.packet i r.1) r.2 hmap

lemma DisplacedNodeTurn.image_rate_sum {f : Flux} {x : ℝ} (T : DisplacedNodeTurn f x)
    (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1) (i : Fin T.pieces)
    (k : ℝ) (hk : k ∈ Icc (T.subdivision i.castSucc) (T.subdivision i.succ)) :
    (∑ r, T.imageRate hx i r k) =
      2*(f.q:ℂ)*∑ j, T.strip.speed j ((k:ℂ)+T.height*Complex.I) := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact signed_node_rate_sum T.strip ht hx j T.height k
    (T.strip_at k (T.piece_mem_turn i k hk)) T.height_pos.ne'
    (T.node i j) (T.a i j) (T.b i j) (T.packet i j k hk)

lemma DisplacedNodeTurn.image_total_time {f : Flux} {x : ℝ} (T : DisplacedNodeTurn f x)
    (ht : |4*x| < 4) (hx : 0 < |x| ∧ |x| < 1)
    (hmap : Continuous (Preprint.squarePatchMap x true)) :
    (∑ i, ∑ r, ∫ s in T.subdivision i.castSucc..T.subdivision i.succ, T.imageRate hx i r s) =
      2*(f.q:ℂ)*((∫ k in (0:ℝ)..2*Real.pi, R f k (4*x)):ℂ) := by
  let total : ℝ → ℂ := fun k => 2*(f.q:ℂ)*∑ j, T.strip.speed j ((k:ℂ)+T.height*Complex.I)
  have htotal : ContinuousOn total (Icc 0 (2*Real.pi)) := by
    intro k hk
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.const_mul
    apply tendsto_finsetSum
    intro j _
    have hw := T.strip_at k hk
    have hs := T.strip.analytic_speed j ((k:ℂ)+T.height*Complex.I) ⟨hw.1.1.le,hw.1.2.le⟩ hw.2
    have hline : ContinuousAt (fun s : ℝ => (s:ℂ)+T.height*Complex.I) k := by fun_prop
    exact ContinuousAt.comp (f := fun s : ℝ => (s:ℂ)+T.height*Complex.I)
      (g := T.strip.speed j) (x := k) hs.continuousAt hline
  have hlast : T.subdivision (Fin.last T.pieces) = 2*Real.pi := T.last
  have hcont : ContinuousOn total (Icc (T.subdivision 0) (T.subdivision (Fin.last T.pieces))) := by
    rw [T.first,hlast]
    exact htotal
  have h := sum_piece_time T.pieces T.subdivision T.monotone (T.imageRate hx) total
    (T.image_rate_continuous ht hx hmap) hcont (T.image_rate_sum ht hx)
  rw [T.first,hlast] at h
  rw [h]
  change (∫ k in (0:ℝ)..2*Real.pi, 2*(f.q:ℂ)*(∑ j, T.strip.speed j ((k:ℂ)+T.height*Complex.I))) = _
  rw [intervalIntegral.integral_const_mul,T.summed_time]

end HarperSquare.ProveWalk



