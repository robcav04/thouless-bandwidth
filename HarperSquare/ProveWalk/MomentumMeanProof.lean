import HarperSquare.ProveWalk.DisplacedImageReturn
import HarperSquare.ProveWalk.SquareRealReturn
import HarperSquare.ProveWalk.MeanRegularity
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Proposition 6.5, Step 3: the total image return gives
integer periods on generic levels. Continuity extends this condition
and zero-level calibration fixes its value, exactly as printed. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set
namespace HarperSquare.ProveWalk

lemma generic_momentum_quantization (f : Flux) :
    ∃ bad : Finset ℂ, ∀ x : ℝ, (x:ℂ) ∉ bad → 0 < |x| → |x| < 1 →
      ∃ n : ℤ, (2*(f.q:ℝ))*(∫ k in (0:ℝ)..2*Real.pi, R f k (4*x)) = n*(4*K x) := by
  obtain ⟨bad,hbad⟩ := generic_displaced_node_turn f
  refine ⟨bad,?_⟩
  intro x hxgood hx0 hx1
  have hx : 0 < |x| ∧ |x| < 1 := ⟨hx0,hx1⟩
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; nlinarith
  obtain ⟨T⟩ := hbad x hxgood hx0 hx1
  obtain ⟨M⟩ := square_global_flow x hx
  letI : T2Space (Preprint.SquareCurve x) := (Preprint.one_site_compactification x hx).2.1
  letI : Nontrivial (Preprint.SquareCurve x) := squareCurve_nontrivial x
  have hmap : Continuous (Preprint.squarePatchMap x true) :=
    ((Preprint.one_site_compactification x hx).2.2.2.1 true).continuous
  have hr := T.image_return M ht hx hmap (squarePhysicalPoint x)
  have hcast : Complex.ofReal ((2*(f.q:ℝ))*(∫ k in (0:ℝ)..2*Real.pi, R f k (4*x))) =
      2*(f.q:ℂ)*((∫ k in (0:ℝ)..2*Real.pi, R f k (4*x)):ℂ) := by rw [intervalIntegral.integral_ofReal]; push_cast; ring
  rw [← hcast] at hr
  exact M.real_return_quantized hx _ hr

lemma momentum_period (f : Flux) : ∀ x : ℝ, x ∈ band →
    (∫ k in (0:ℝ)..2*Real.pi, R f k (4*x)) = 4*K x := by
  classical
  obtain ⟨bad,hbad⟩ := generic_momentum_quantization f
  let badR : Finset ℝ := insert 0 (bad.image Complex.re)
  let U : Set band := Subtype.val ⁻¹' (badR : Set ℝ)ᶜ
  have hd : Dense (badR : Set ℝ)ᶜ := badR.finite_toSet.countable.dense_compl ℝ
  have hU : Dense U := hd.preimage isOpen_Ioo.isOpenMap_subtype_val
  apply momentum_period_of_generic_quantization f U hU
  intro x hx
  have hxgood : x.val ∉ badR := hx
  have hx0 : x.val ≠ 0 := by
    intro he
    apply hxgood
    rw [he]
    exact Finset.mem_insert_self _ _
  have hxbad : (x.val:ℂ) ∉ bad := by
    intro he
    apply hxgood
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨(x.val:ℂ),he,Complex.ofReal_re x.val⟩
  exact hbad x.val hxbad (abs_pos.mpr hx0) (abs_lt.mpr x.property)

end HarperSquare.ProveWalk


