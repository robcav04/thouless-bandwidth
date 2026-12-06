import HarperSquare.ProveWalk.ElapsedPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-! Proposition 7.3 Step 2: a complete physical circuit
has a nonzero elapsed-time increment. Its analytic time integral
therefore covers the real time line, including all momentum stops. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set MeasureTheory
namespace HarperSquare.ProveWalk

lemma elapsed_add_period (speed : ℝ → ℝ) (hc : Continuous speed) (L : ℝ)
    (hper : Function.Periodic speed L) (a k : ℝ) :
    elapsedPrimitive speed a (k+L) = elapsedPrimitive speed a k+∫ s in (0:ℝ)..L, speed s := by
  unfold elapsedPrimitive
  rw [hper.intervalIntegral_add_eq_add a k (fun r s => hc.intervalIntegrable r s),
    hper.intervalIntegral_add_eq a 0,zero_add]

lemma elapsed_at_zsmul (speed : ℝ → ℝ) (hc : Continuous speed) (L : ℝ)
    (hper : Function.Periodic speed L) (a : ℝ) (n : ℤ) :
    elapsedPrimitive speed a (a+(n:ℝ)*L) = (n:ℝ)*(∫ s in (0:ℝ)..L, speed s) := by
  have h := hper.intervalIntegral_add_zsmul_eq n a (fun r s => hc.intervalIntegrable r s)
  rw [hper.intervalIntegral_add_eq a 0,zero_add] at h
  simpa only [elapsedPrimitive,zsmul_eq_mul] using h

lemma continuous_surjective_of_positive_lattice (F : ℝ → ℝ) (hc : Continuous F)
    (a L P : ℝ) (hP : 0 < P) (hvalues : ∀ n : ℤ, F (a+(n:ℝ)*L) = (n:ℝ)*P) :
    Function.Surjective F := by
  have hconn : IsPreconnected (range F) := by
    simpa only [image_univ] using (isPreconnected_univ : IsPreconnected (univ : Set ℝ)).image F hc.continuousOn
  intro y
  let n : ℤ := ⌊y/P⌋
  have hlo : (n:ℝ)*P ≤ y := (le_div_iff₀ hP).mp (Int.floor_le (y/P))
  have hhi : y ≤ ((n+1:ℤ):ℝ)*P := by
    have h := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (y/P))
    simpa only [Int.cast_add,Int.cast_one] using h.le
  change y ∈ range F
  exact hconn.ordConnected.out ⟨a+(n:ℝ)*L,hvalues n⟩
    ⟨a+((n+1:ℤ):ℝ)*L,hvalues (n+1)⟩ ⟨hlo,hhi⟩

lemma continuous_surjective_of_lattice (F : ℝ → ℝ) (hc : Continuous F)
    (a L P : ℝ) (hP : P ≠ 0) (hvalues : ∀ n : ℤ, F (a+(n:ℝ)*L) = (n:ℝ)*P) :
    Function.Surjective F := by
  by_cases hpos : 0 < P
  · exact continuous_surjective_of_positive_lattice F hc a L P hpos hvalues
  have hneg : P < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hP
  have hvalues' : ∀ n : ℤ, (-F (a+(n:ℝ)*L)) = (n:ℝ)*(-P) := by
    intro n
    rw [hvalues n]
    ring
  have hsurj := continuous_surjective_of_positive_lattice (fun t => -F t) hc.neg a L (-P)
    (neg_pos.mpr hneg) hvalues'
  intro y
  obtain ⟨t,ht⟩ := hsurj (-y)
  refine ⟨t,?_⟩
  linear_combination -ht

lemma elapsed_periodic_surjective (speed : ℝ → ℝ) (hc : Continuous speed) (L : ℝ)
    (hper : Function.Periodic speed L) (hP : (∫ s in (0:ℝ)..L, speed s) ≠ 0) (a : ℝ) :
    Function.Surjective (elapsedPrimitive speed a) := by
  have hτc : Continuous (elapsedPrimitive speed a) := continuous_iff_continuousAt.mpr
    (fun k => (elapsed_primitive_derivative speed hc a k).continuousAt)
  exact continuous_surjective_of_lattice _ hτc a L _ hP (elapsed_at_zsmul speed hc L hper a)

end HarperSquare.ProveWalk

