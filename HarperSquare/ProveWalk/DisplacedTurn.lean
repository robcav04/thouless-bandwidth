import HarperSquare.ProveWalk.ShiftedLevel
import HarperSquare.ProveWalk.NodeExceptionalLevels

/-! Proposition 6.5, Step 2: choose the actual displaced turn
on a generic level. It stays on the torus, avoids the localized node-chart
exceptional equation, and has the same total time as the physical scan. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set
namespace HarperSquare.ProveWalk

lemma generic_displaced_turn (f : Flux) (d : AxialParameters) (hd : d ≠ 0) :
    ∃ bad : Finset ℂ, ∀ (x : ℝ), (x:ℂ) ∉ bad → x ≠ 0 → |4*x| < 4 →
      ∀ (C : IncreasingBranches f (4*x)) (S : BranchStrip C),
      ∃ h : ℝ, 0 < h ∧ h < S.radius ∧
        (∀ (j : Fin f.q) (k : ℝ), k ∈ Icc 0 (2*Real.pi) →
          let p := (complexRapidity ((k:ℂ)+h*Complex.I),S.z j ((k:ℂ)+h*Complex.I))
          p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ D f p.1 p.2 = (4*x:ℂ) ∧
            axialParameterValue d (axialCoordinates p) ≠ 0) ∧
        (∫ k in (0:ℝ)..2*Real.pi, ∑ j, S.speed j ((k:ℂ)+h*Complex.I)) =
          ((∫ k in (0:ℝ)..2*Real.pi, R f k (4*x)):ℂ) := by
  obtain ⟨bad,hbad⟩ := axial_parameter_exceptional_levels f d hd
  refine ⟨bad,?_⟩
  intro x hx hx0 ht C S
  let E : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ D f p.1 p.2 = 4*(x:ℂ) ∧
    axialParameterValue d (axialCoordinates p) = 0}
  have hE : E.Finite := hbad (x:ℂ) hx (Complex.ofReal_ne_zero.mpr hx0)
  obtain ⟨h,hpos,hr,havoid⟩ := shift_height_avoiding_finite E hE S.radius S.positive
  refine ⟨h,hpos,hr,?_,S.shifted_scan_time h (by simpa only [abs_of_pos hpos] using hr)⟩
  intro j k hk
  let w : ℂ := (k:ℂ)+h*Complex.I
  have him : w.im = h := by simp [w]
  have him0 : w.im ≠ 0 := by rw [him]; exact hpos.ne'
  have hw : w ∈ branchStripInterior S := by
    constructor
    · simp only [w,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
      constructor <;> linarith [hk.1,hk.2]
    · rw [him,abs_of_pos hpos]
      exact hr
  have hu := complexRapidity_ne_zero w him0
  have hz := S.z_ne_zero ht j w hw
  have hlevel := S.complex_level ht j w hw him0
  refine ⟨hu,hz,hlevel,?_⟩
  intro he
  apply havoid k (S.z j w)
  exact ⟨hu,hz,hlevel,he⟩

end HarperSquare.ProveWalk
