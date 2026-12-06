import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Real
import Mathlib.Tactic

/-! Proposition 7.3 Step 2: a nonempty closed symmetric
set of physical heights missing zero has a nearest positive height. -/
set_option autoImplicit false
noncomputable section
open Set
namespace HarperSquare.ProveWalk

lemma nearest_symmetric_closed_height (H : Set ℝ) (hclosed : IsClosed H)
    (hsym : ∀ y ∈ H, -y ∈ H) (hne : H.Nonempty) (hzero : (0:ℝ) ∉ H) :
    ∃ h : ℝ, 0 < h ∧ h ∈ H ∧ -h ∈ H ∧ ∀ y ∈ H, h ≤ |y| := by
  let P : Set ℝ := H ∩ Ici 0
  have hPclosed : IsClosed P := hclosed.inter isClosed_Ici
  have habs (y : ℝ) (hy : y ∈ H) : |y| ∈ P := by
    refine ⟨?_,abs_nonneg y⟩
    rcases le_total 0 y with hy0 | hy0
    · simpa only [abs_of_nonneg hy0] using hy
    · simpa only [abs_of_nonpos hy0] using hsym y hy
  have hPne : P.Nonempty := by obtain ⟨y,hy⟩ := hne; exact ⟨|y|,habs y hy⟩
  have hPbd : BddBelow P := ⟨0,fun _ hy => hy.2⟩
  have hleast := hPclosed.isLeast_csInf hPne hPbd
  have hpos : 0 < sInf P := lt_of_le_of_ne hleast.1.2 (by
    intro he
    apply hzero
    simpa only [← he] using hleast.1.1)
  exact ⟨sInf P,hpos,hleast.1.1,hsym _ hleast.1.1,fun y hy => hleast.2 (habs y hy)⟩

end HarperSquare.ProveWalk
