import HarperSquare.StopProofs.ClockPresheaf
import Mathlib.Data.Fintype.EquivFin

noncomputable section
open scoped Topology
open Filter Set TopologicalSpace CategoryTheory
namespace HarperSquare.StopProofs

lemma global_section_monodromy {ι : Type*} [Fintype ι]
    (P : ℝ → BranchValue → Prop) (T : ℝ)
    (hperiodic : ∀ x v, P (x+T) v ↔ P x v)
    (S : ι → BranchSection P ⊤)
    (hbij : Function.Bijective (fun i => (branchPresheaf P).germ ⊤ 0 (by trivial) (S i))) :
    ∃ σ : Equiv.Perm ι, ∀ i x, (S i).val (x+T)=(S (σ i)).val x := by
  classical
  let A : ι → BranchSection P ⊤ := fun i =>
    ⟨(fun x => (S i).val (x+T)),by
      intro x _
      exact ((S i).analytic (x+T) (by trivial)).comp_of_eq
        (analyticAt_id.add analyticAt_const) rfl,by
      intro x _
      exact (hperiodic x _).mp ((S i).admissible (x+T) (by trivial)),by
      intro x hx
      simp at hx⟩
  have hm (i : ι) : ∃ j, (branchPresheaf P).germ ⊤ 0 (by trivial) (S j)=
      (branchPresheaf P).germ ⊤ 0 (by trivial) (A i) := hbij.surjective _
  let m : ι → ι := fun i => Classical.choose (hm i)
  have he (i : ι) : A i=S (m i) := (branch_germ_injective P ⊤ isPreconnected_univ 0
    (by trivial) (Classical.choose_spec (hm i))).symm
  have hmi : Function.Injective m := by
    intro i j hij
    have ha : A i=A j := (he i).trans ((congrArg S hij).trans (he j).symm)
    have hs : S i=S j := by
      apply BranchSection.ext
      intro x
      have h := congrArg (fun r : BranchSection P ⊤ => r.val (x-T)) ha
      simpa only [A,sub_add_cancel] using h
    apply hbij.injective
    exact congrArg (fun r : BranchSection P ⊤ => (branchPresheaf P).germ ⊤ 0 (by trivial) r) hs
  let σ : Equiv.Perm ι := Equiv.ofBijective m ⟨hmi,Finite.surjective_of_injective hmi⟩
  refine ⟨σ,?_⟩
  intro i x
  exact congrArg (fun r : BranchSection P ⊤ => r.val x) (he i)

end HarperSquare.StopProofs
