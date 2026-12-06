import HarperSquare.ProveWalk.LevelGraph
import HarperSquare.PreprintSquareCurve
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Lemma 6.4(ii): away from a branch point, u is an
actual open coordinate on the concrete quartic patch and R is an
analytic function of u. The local time coordinate is then its dual
time primitive. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

def squareEquation (x : ℝ) (p : TimePair) : ℂ :=
  p.2^2-Preprint.squareQuartic x p.1

lemma squareEquation_analytic (x : ℝ) (p : TimePair) :
    AnalyticAt ℂ (squareEquation x) p := by
  unfold squareEquation Preprint.squareQuartic
  exact (analyticAt_snd.pow 2).sub (((analyticAt_const.add (analyticAt_fst.pow 2)).pow 2).sub
    (analyticAt_const.mul (analyticAt_fst.pow 2)))

lemma square_patch_graph_nonbranch (x : ℝ) (p : Preprint.SquarePatch x)
    (hR : p.val.2 ≠ 0) :
    ∃ g : ℂ → ℂ, ∃ e : OpenPartialHomeomorph (Preprint.SquarePatch x) ℂ,
      g p.val.1 = p.val.2 ∧ AnalyticAt ℂ g p.val.1 ∧ p ∈ e.source ∧
      (∀ q, e q = q.val.1) ∧ ∀ z ∈ e.target, (e.symm z).val = (z,g z) := by
  have hd : HasDerivAt (fun z : ℂ => squareEquation x (p.val.1,z)) (2*p.val.2) p.val.2 := by
    simpa only [squareEquation,Pi.pow_apply,id_eq,show 2-1 = (1:ℕ) by decide,pow_one,mul_one] using!
      ((hasDerivAt_id p.val.2).pow 2).sub_const (Preprint.squareQuartic x p.val.1)
  obtain ⟨g,e,hg0,hga,hp,hfst,hinv⟩ := analytic_level_graph (squareEquation x) p.val
    (2*p.val.2) (squareEquation_analytic x p.val) hd (mul_ne_zero (by norm_num) hR)
  have hHp : squareEquation x p.val = 0 := sub_eq_zero.mpr p.property
  have hset : {q : TimePair | squareEquation x q = squareEquation x p.val} =
      {q : TimePair | q.2^2 = Preprint.squareQuartic x q.1} := by
    ext q
    change squareEquation x q = squareEquation x p.val ↔ _
    rw [hHp]
    exact sub_eq_zero
  let h := Homeomorph.setCongr hset
  let e' := h.symm.toOpenPartialHomeomorph.trans e
  refine ⟨g,e',hg0,hga,?_,?_,?_⟩
  · change p ∈ h.symm.toOpenPartialHomeomorph.source ∧ h.symm p ∈ e.source
    exact ⟨trivial,hp⟩
  · intro q
    exact hfst (h.symm q)
  · intro z hz
    change (h (e.symm z)).val = (z,g z)
    exact hinv z hz.1

end HarperSquare.ProveWalk
