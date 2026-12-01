import HarperSquare.BlockSteps.PrimitiveFilter

/-! Proposition 2.1, first paragraph: primitive-root invariance restricts
both net hop counts to multiples of q. The determinant's q-step budget
then leaves zero winding and the four straight oriented windings. -/
noncomputable section
open Finset
namespace HarperSquare.BlockSteps

theorem period_winding_assignments (f : Flux) (h : Fin f.q → Fin 5)
    (ha : (f.q:ℤ) ∣ ∑ j, eastWinding (h j))
    (hb : (f.q:ℤ) ∣ ∑ j, northWinding (h j)) :
    ((∑ j, eastWinding (h j)) = 0 ∧ (∑ j, northWinding (h j)) = 0) ∨
      h = (fun _ => 1) ∨ h = (fun _ => 2) ∨ h = (fun _ => 3) ∨ h = (fun _ => 4) := by
  rcases five_windings f.q f.q_pos _ _ ha hb (determinant_winding_budget h) with
    hz | he | he | hn | hn
  · exact Or.inl hz
  · right; left
    apply extremal_assignment h eastWinding 1 _ _ he.1
    · intro b; fin_cases b <;> norm_num [eastWinding]
    · intro b; fin_cases b <;> norm_num [eastWinding]
  · right; right; left
    apply extremal_assignment h (fun b => -eastWinding b) 2
    · intro b; fin_cases b <;> norm_num [eastWinding]
    · intro b; fin_cases b <;> norm_num [eastWinding]
    · rw [sum_neg_distrib,he.1,neg_neg]
  · right; right; right; left
    apply extremal_assignment h northWinding 3 _ _ hn.2
    · intro b; fin_cases b <;> norm_num [northWinding]
    · intro b; fin_cases b <;> norm_num [northWinding]
  · right; right; right; right
    apply extremal_assignment h (fun b => -northWinding b) 4
    · intro b; fin_cases b <;> norm_num [northWinding]
    · intro b; fin_cases b <;> norm_num [northWinding]
    · rw [sum_neg_distrib,hn.2,neg_neg]

/-- Once the two primitive-root filters have been applied, changing the
elementary twists can change only the four straight-cycle contributions. -/
theorem filtered_twist_difference (f : Flux) (c : (Fin f.q → Fin 5) → ℂ) (z w : ℂ) :
    (∑ h : Fin f.q → Fin 5,
      c h*z^(∑ j, eastWinding (h j))*w^(∑ j, northWinding (h j))*
        windingFilter f (∑ j, eastWinding (h j))*
        windingFilter f (∑ j, northWinding (h j))) -
    (∑ h : Fin f.q → Fin 5,
      c h*windingFilter f (∑ j, eastWinding (h j))*
        windingFilter f (∑ j, northWinding (h j))) =
      c (fun _ => 1)*(z^(f.q)-1) + c (fun _ => 2)*(z^(-(f.q:ℤ))-1) +
      c (fun _ => 3)*(w^(f.q)-1) + c (fun _ => 4)*(w^(-(f.q:ℤ))-1) := by
  classical
  letI : Nonempty (Fin f.q) := ⟨⟨0,f.q_pos⟩⟩
  have hterm (h : Fin f.q → Fin 5) :
      c h*z^(∑ j, eastWinding (h j))*w^(∑ j, northWinding (h j))*
          windingFilter f (∑ j, eastWinding (h j))*
          windingFilter f (∑ j, northWinding (h j)) -
        c h*windingFilter f (∑ j, eastWinding (h j))*
          windingFilter f (∑ j, northWinding (h j)) =
      (if h = (fun _ => 1) then c h*(z^f.q-1) else 0) +
      (if h = (fun _ => 2) then c h*(z^(-(f.q:ℤ))-1) else 0) +
      (if h = (fun _ => 3) then c h*(w^f.q-1) else 0) +
      (if h = (fun _ => 4) then c h*(w^(-(f.q:ℤ))-1) else 0) := by
    by_cases h1 : h = (fun _ => 1)
    · subst h
      simp [eastWinding,northWinding,windingFilter_eq,funext_iff]
      <;> ring
    by_cases h2 : h = (fun _ => 2)
    · subst h
      simp [eastWinding,northWinding,windingFilter_eq,funext_iff]
      <;> ring
    by_cases h3 : h = (fun _ => 3)
    · subst h
      simp [eastWinding,northWinding,windingFilter_eq,funext_iff]
      <;> ring
    by_cases h4 : h = (fun _ => 4)
    · subst h
      simp [eastWinding,northWinding,windingFilter_eq,funext_iff]
      <;> ring
    simp only [h1,h2,h3,h4,ite_false,add_zero]
    by_cases ha : (f.q:ℤ) ∣ ∑ j, eastWinding (h j)
    · by_cases hb : (f.q:ℤ) ∣ ∑ j, northWinding (h j)
      · have hh := period_winding_assignments f h ha hb
        rcases hh with hz | hh | hh | hh | hh
        · simp [hz.1,hz.2]
        · exact (h1 hh).elim
        · exact (h2 hh).elim
        · exact (h3 hh).elim
        · exact (h4 hh).elim
      · simp [windingFilter_eq,hb]
    · simp [windingFilter_eq,ha]
  rw [← sum_sub_distrib]
  simp_rw [hterm]
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

end HarperSquare.BlockSteps
