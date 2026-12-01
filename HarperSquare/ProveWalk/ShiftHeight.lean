import HarperSquare.ProveWalk.BranchStrip
import HarperSquare.LayerProofs.LayerCoordinate
import Mathlib.Order.Interval.Set.Infinite

/-! Proposition 6.5, Step 2: choose a nonzero height avoiding
the finite exceptional points. In the complex momentum coordinate the
height is log|w|, so finitely many exceptional u-values exclude only
finitely many heights. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set
namespace HarperSquare.ProveWalk

def complexMomentum (w : ℂ) : ℂ := Complex.exp (-Complex.I*w)
def complexRapidity (w : ℂ) : ℂ := control (complexMomentum w)

lemma complexMomentum_norm (w : ℂ) : ‖complexMomentum w‖ = Real.exp w.im := by
  simp [complexMomentum,Complex.norm_exp,Complex.mul_re]

lemma control_add_I_ne_zero (w : ℂ) (hw : w ≠ 1) : control w+Complex.I ≠ 0 := by
  have hden : 1-w ≠ 0 := sub_ne_zero.mpr hw.symm
  have he : control w+Complex.I = 2*Complex.I/(1-w) := by
    unfold control
    field_simp [hden]
    ring
  rw [he]
  exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hden

lemma layerMultiplier_control (w : ℂ) (hw : w ≠ 1) : layerMultiplier (control w) = w := by
  have hden : 1-w ≠ 0 := sub_ne_zero.mpr hw.symm
  apply (div_eq_iff (control_add_I_ne_zero w hw)).mpr
  unfold control
  field_simp [hden]
  ring

lemma complexMomentum_nonstops (w : ℂ) (hw : w.im ≠ 0) :
    complexMomentum w ≠ 1 ∧ complexMomentum w ≠ -1 := by
  constructor <;> intro he <;> have hn := congrArg norm he <;>
    rw [complexMomentum_norm] at hn <;>
    apply hw <;> apply Real.exp_injective <;> simpa using hn

lemma complexRapidity_ne_zero (w : ℂ) (hw : w.im ≠ 0) : complexRapidity w ≠ 0 :=
  LayerProofs.control_ne_zero _ (complexMomentum_nonstops w hw).1 (complexMomentum_nonstops w hw).2

lemma complexRapidity_height (w : ℂ) (hw : w.im ≠ 0) :
    Real.log ‖layerMultiplier (complexRapidity w)‖ = w.im := by
  rw [complexRapidity,layerMultiplier_control _ (complexMomentum_nonstops w hw).1,
    complexMomentum_norm,Real.log_exp]

lemma shift_height_avoiding_finite (E : Set (ℂ × ℂ)) (hE : E.Finite)
    (r : ℝ) (hr : 0 < r) :
    ∃ h : ℝ, 0 < h ∧ h < r ∧ ∀ (k : ℝ) (z : ℂ),
      (complexRapidity ((k:ℂ)+h*Complex.I),z) ∉ E := by
  let H : Set ℝ := (fun p : ℂ × ℂ => Real.log ‖layerMultiplier p.1‖) '' E
  have hH : H.Finite := hE.image _
  obtain ⟨h,hh,hnot⟩ := (Set.Ioo_infinite hr).exists_notMem_finite hH
  refine ⟨h,hh.1,hh.2,?_⟩
  intro k z he
  apply hnot
  refine ⟨(complexRapidity ((k:ℂ)+h*Complex.I),z),he,?_⟩
  have him : (((k:ℂ)+h*Complex.I)).im = h := by simp
  simpa only [Prod.fst,him] using
    complexRapidity_height ((k:ℂ)+h*Complex.I) (by rw [him]; exact hh.1.ne')

end HarperSquare.ProveWalk
