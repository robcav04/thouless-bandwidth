import HarperSquare.ProveSiteRes.FreeSquare
import HarperSquare.BlockSteps.TorusFibres
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
open scoped Topology ENNReal
open MeasureTheory MeasureTheory.Measure Set
namespace HarperSquare.ProveSiteRes

abbrev PhaseCircle := AddCircle (2*Real.pi)
abbrev PhaseTorus := PhaseCircle × PhaseCircle

instance positive_circle_period : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def circleLaw : Measure PhaseCircle :=
  (ENNReal.ofReal (2*Real.pi))⁻¹ • volume
def circleProjection (p : ℝ × ℝ) : PhaseTorus :=
  ((p.1:PhaseCircle),(p.2:PhaseCircle))
def circleCos (θ : PhaseCircle) : ℝ := Real.cos_periodic.lift θ
theorem circleCos_coe (x : ℝ) : circleCos (x:PhaseCircle) = Real.cos x := rfl
theorem circleCos_continuous : Continuous circleCos :=
  Real.continuous_cos.quotient_liftOn' _
def diagonalCover : PhaseTorus →+ PhaseTorus where
  toFun p := (p.1+p.2,p.1-p.2)
  map_zero' := by simp
  map_add' p q := by ext <;> dsimp <;> abel

theorem projection_circle_map :
    Measure.map (fun x : ℝ => (x:PhaseCircle)) angleLaw = circleLaw := by
  rw [angleLaw,Measure.map_smul _ (by fun_prop)]
  have h := (AddCircle.measurePreserving_mk (2*Real.pi) 0).map_eq
  simpa only [zero_add,circleLaw] using congrArg
    (fun μ : Measure PhaseCircle => (ENNReal.ofReal (2*Real.pi))⁻¹ • μ) h

instance circle_probability : IsProbabilityMeasure circleLaw := by
  rw [← projection_circle_map]
  infer_instance

instance circle_haar : IsAddHaarMeasure circleLaw := by
  apply IsAddHaarMeasure.smul
  · exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem projection_torus_map : Measure.map circleProjection angleTorus = circleLaw.prod circleLaw := by
  have h := Measure.map_prod_map angleLaw angleLaw
    (f := fun x : ℝ => (x:PhaseCircle)) (g := fun x : ℝ => (x:PhaseCircle))
    (by fun_prop) (by fun_prop)
  rw [projection_circle_map] at h
  exact h.symm

theorem diagonalCover_surjective : Function.Surjective diagonalCover := by
  rintro ⟨u,v⟩
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective v
  refine ⟨((((a+b)/2:ℝ):PhaseCircle),(((a-b)/2:ℝ):PhaseCircle)),?_⟩
  apply Prod.ext
  · change (((a+b)/2:ℝ):PhaseCircle)+(((a-b)/2:ℝ):PhaseCircle) = (a:PhaseCircle)
    rw [← AddCircle.coe_add]
    congr 1
    ring
  · change (((a+b)/2:ℝ):PhaseCircle)-(((a-b)/2:ℝ):PhaseCircle) = (b:PhaseCircle)
    rw [← AddCircle.coe_sub]
    congr 1
    ring

/-- Appendix A.1, Step 2: the kernel consists of zero and the simultaneous half-turn. -/
theorem diagonalCover_kernel :
    {p : PhaseTorus | diagonalCover p = 0} =
      {0,(((Real.pi:ℝ):PhaseCircle),((Real.pi:ℝ):PhaseCircle))} := by
  ext p
  simp only [Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  change (p.1+p.2,p.1-p.2) = (0,0) ↔ _
  rw [Prod.ext_iff]
  exact BlockSteps.diagonal_torus_kernel p

/-- Appendix A.1, Step 2: every fibre is a translate of the two-point kernel. -/
theorem diagonalCover_two_point_fibres (y : PhaseTorus) :
    ∃ p : PhaseTorus, {x | diagonalCover x = y} =
      {p,p+(((Real.pi:ℝ):PhaseCircle),((Real.pi:ℝ):PhaseCircle))} ∧
      p ≠ p+(((Real.pi:ℝ):PhaseCircle),((Real.pi:ℝ):PhaseCircle)) := by
  obtain ⟨p,rfl⟩ := diagonalCover_surjective y
  refine ⟨p,BlockSteps.fibre_of_two_point_kernel diagonalCover _ ?_ ?_ p⟩
  · intro h
    exact BlockSteps.phaseCircle_halfturn_ne_zero (congrArg Prod.fst h)
  · intro x
    have h := Set.ext_iff.mp diagonalCover_kernel x
    simpa only [Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff] using h

/-- Appendix A.1, Step 2: the diagonal torus map is exactly two-to-one. -/
theorem diagonalCover_fibre_ncard (y : PhaseTorus) :
    Set.ncard {x | diagonalCover x = y} = 2 := by
  obtain ⟨p,hp,hne⟩ := diagonalCover_two_point_fibres y
  rw [hp,Set.ncard_pair hne]

/-- Appendix A.1, Step 2: the two-to-one angle covering preserves the
normalized uniform torus law, by Haar invariance and surjectivity. -/
theorem diagonalCover_preserving :
    MeasurePreserving diagonalCover (circleLaw.prod circleLaw) (circleLaw.prod circleLaw) := by
  apply AddMonoidHom.measurePreserving
  · change Continuous (fun p : PhaseTorus => (p.1+p.2,p.1-p.2))
    fun_prop
  · exact diagonalCover_surjective
  · rfl

def circleDispersion (p : PhaseTorus) : ℝ :=
  2*circleCos p.1+2*circleCos p.2
def circleProduct (p : PhaseTorus) : ℝ :=
  4*circleCos p.1*circleCos p.2

theorem circle_dispersion_cover (p : PhaseTorus) :
    circleDispersion (diagonalCover p) = circleProduct p := by
  rcases p with ⟨u,v⟩
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective v
  change 2*Real.cos (a+b)+2*Real.cos (a-b) = 4*Real.cos a*Real.cos b
  rw [Real.cos_add,Real.cos_sub]
  ring

theorem circle_map_lift (F : PhaseTorus → ℝ) (hF : Measurable F) :
    Measure.map F (circleLaw.prod circleLaw) =
      Measure.map (fun p : ℝ × ℝ => F (circleProjection p)) angleTorus := by
  rw [← projection_torus_map,Measure.map_map hF (by unfold circleProjection; fun_prop)]
  rfl

theorem free_law_rotated : freeLaw =
    Measure.map (fun p : ℝ × ℝ => 4*Real.cos p.1*Real.cos p.2) angleTorus := by
  have hs : Measurable circleDispersion := by
    unfold circleDispersion
    exact ((circleCos_continuous.comp continuous_fst).const_mul 2 |>.add
      ((circleCos_continuous.comp continuous_snd).const_mul 2)).measurable
  have hp : Measurable circleProduct := by
    unfold circleProduct
    exact (((circleCos_continuous.comp continuous_fst).const_mul 4).mul
      (circleCos_continuous.comp continuous_snd)).measurable
  have he : Measure.map circleDispersion (circleLaw.prod circleLaw) =
      Measure.map circleProduct (circleLaw.prod circleLaw) := by
    calc
      _ = Measure.map circleDispersion
          (Measure.map diagonalCover (circleLaw.prod circleLaw)) :=
        congrArg (Measure.map circleDispersion) diagonalCover_preserving.map_eq.symm
      _ = Measure.map (circleDispersion ∘ diagonalCover) (circleLaw.prod circleLaw) :=
        Measure.map_map hs diagonalCover_preserving.measurable
      _ = _ := by congr 1; funext p; exact circle_dispersion_cover p
  calc
    freeLaw = Measure.map circleDispersion (circleLaw.prod circleLaw) := by
      rw [circle_map_lift _ hs]
      rfl
    _ = Measure.map circleProduct (circleLaw.prod circleLaw) := he
    _ = _ := by
      rw [circle_map_lift _ hp]
      rfl

end HarperSquare.ProveSiteRes
