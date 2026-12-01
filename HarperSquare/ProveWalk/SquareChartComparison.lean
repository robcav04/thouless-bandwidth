import HarperSquare.ProveWalk.SquareCurveTimeCharts
import HarperSquare.ProveWalk.SquareAtlasVelocity

/-! Lemma 6.4(i)--(ii): comparison of the concrete
coordinates and time differentials on an overlap of quartic charts.
Equal-side coordinates coincide; opposite-side coordinates use the
printed reciprocal transition with its nonzero denominator. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

lemma square_patch_same_side_injective (x : ℝ) (side : Bool) (a b : Preprint.SquarePatch x)
    (h : Preprint.squarePatchMap x side a = Preprint.squarePatchMap x side b) : a = b := by
  rcases square_patch_maps_eq x (side,a) (side,b) h with he | ht
  · exact congrArg Prod.snd he
  · exact False.elim (ht.1 rfl)

lemma square_patch_different_coordinates (x : ℝ) (s t : Bool) (hs : s ≠ t)
    (a b : Preprint.SquarePatch x)
    (h : Preprint.squarePatchMap x s a = Preprint.squarePatchMap x t b) :
    a.val.1 ≠ 0 ∧ b.val = quarticTransition a.val := by
  rcases square_patch_maps_eq x (s,a) (t,b) h with he | ht
  · exact False.elim (hs (congrArg Prod.fst he))
  · exact ⟨ht.2.1,Prod.ext ht.2.2.1 ht.2.2.2⟩

lemma SquareCurveTimeChart.overlap_same_side {x : ℝ} (A B : SquareCurveTimeChart x)
    (hs : A.side = B.side) (t : ℂ) (ht : t ∈ B.chart.target)
    (hA : B.chart.symm t ∈ A.chart.source) :
    A.chart (B.chart.symm t) = A.affine.time (B.affine.chart.symm t).val ∧
    AnalyticAt ℂ A.affine.time (B.affine.chart.symm t).val ∧
    fderiv ℂ A.affine.time (B.affine.chart.symm t).val
      (Preprint.squareVelocity x B.side (B.affine.chart.symm t).val) = 1 := by
  obtain ⟨a,ha,haP,haT⟩ := A.source_lift _ hA
  have he : a = B.affine.chart.symm t := by
    apply square_patch_same_side_injective x B.side
    have hsmap : Preprint.squarePatchMap x B.side a = Preprint.squarePatchMap x A.side a :=
      congrArg (fun side => Preprint.squarePatchMap x side a) hs.symm
    exact hsmap.trans (haP.trans (B.inverse t ht))
  have htime := A.affine.represents a ha
  have han := A.affine.analytic a ha
  have hd := A.affine.dual a ha
  rw [he] at htime han hd haT
  have hv : Preprint.squareVelocity x A.side (B.affine.chart.symm t).val =
      Preprint.squareVelocity x B.side (B.affine.chart.symm t).val :=
    congrArg (fun side => Preprint.squareVelocity x side (B.affine.chart.symm t).val) hs
  have hde := congrArg (fun v : TimePair => fderiv ℂ A.affine.time (B.affine.chart.symm t).val v) hv
  exact ⟨haT.trans htime,han,hde.symm.trans hd⟩

lemma SquareCurveTimeChart.overlap_different_sides {x : ℝ} (A B : SquareCurveTimeChart x)
    (hs : A.side ≠ B.side) (t : ℂ) (ht : t ∈ B.chart.target)
    (hA : B.chart.symm t ∈ A.chart.source) :
    (B.affine.chart.symm t).val.1 ≠ 0 ∧
    A.chart (B.chart.symm t) = A.affine.time (quarticTransition (B.affine.chart.symm t).val) ∧
    AnalyticAt ℂ A.affine.time (quarticTransition (B.affine.chart.symm t).val) ∧
    fderiv ℂ A.affine.time (quarticTransition (B.affine.chart.symm t).val)
      (Preprint.squareVelocity x A.side (quarticTransition (B.affine.chart.symm t).val)) = 1 := by
  obtain ⟨a,ha,haP,haT⟩ := A.source_lift _ hA
  have hm : Preprint.squarePatchMap x B.side (B.affine.chart.symm t) =
      Preprint.squarePatchMap x A.side a := (B.inverse t ht).symm.trans haP.symm
  obtain ⟨hunit,he⟩ := square_patch_different_coordinates x B.side A.side (Ne.symm hs)
    (B.affine.chart.symm t) a hm
  have htime := haT.trans (A.affine.represents a ha)
  have han := A.affine.analytic a ha
  have hd := A.affine.dual a ha
  rw [he] at htime han hd
  exact ⟨hunit,htime,han,hd⟩

end HarperSquare.ProveWalk
