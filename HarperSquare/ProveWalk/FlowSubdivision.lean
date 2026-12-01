import HarperSquare.PreprintFlow

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace HarperSquare.ProveWalk

/-- Lemma 6.4(i): concatenate finitely many chart advances by the addition law. -/
lemma flow_subdivision {X : Type*} [TopologicalSpace X]
    (Φ : Preprint.GlobalComplexFlow X) (n : ℕ) :
    ∀ (times : Fin n → ℂ) (vertices : Fin (n+1) → X),
      (∀ j, Φ.act (times j) (vertices j.castSucc) = vertices j.succ) →
      Φ.act (∑ j, times j) (vertices 0) = vertices ⟨n,Nat.lt_succ_self n⟩ := by
  induction n with
  | zero =>
    intro times vertices hstep
    simpa using Φ.zero (vertices 0)
  | succ n ih =>
    intro times vertices hstep
    have hzero : Φ.act (times 0) (vertices 0) = vertices (Fin.succ 0) := by
      simpa using hstep 0
    rw [Fin.sum_univ_succ, add_comm (times 0), Φ.add, hzero]
    simpa using ih (fun j => times j.succ) (fun j => vertices j.succ)
      (fun j => hstep j.succ)

end HarperSquare.ProveWalk
