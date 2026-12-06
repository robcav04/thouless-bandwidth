import HarperSquare.ProveWalk.SquareRadical

/-! Proposition 6.5, Steps 2--3: actual image paths on
the concrete quartic are defined on their valid local charts. A
fixed value extends them outside that domain; along every charted
piece the equation holds in a neighborhood, so the extension is
continuous and equals the literal affine image. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

def guardedSquarePatch (x : ℝ) (p : TimePair) : Preprint.SquarePatch x := by
  classical
  exact if h : p.2^2 = Preprint.squareQuartic x p.1 then ⟨p,h⟩
    else ⟨(0,1),by norm_num [Preprint.SquarePatch,Preprint.squareQuartic]⟩

def guardedSquareCurve (x : ℝ) (p : TimePair) : Preprint.SquareCurve x :=
  Preprint.squarePatchMap x true (guardedSquarePatch x p)

lemma guarded_square_patch_value (x : ℝ) (p : TimePair)
    (h : p.2^2 = Preprint.squareQuartic x p.1) : (guardedSquarePatch x p).val = p := by
  simp [guardedSquarePatch,h]

lemma guarded_square_curve_of_level (x : ℝ) (p : TimePair)
    (h : p.2^2 = Preprint.squareQuartic x p.1) :
    guardedSquareCurve x p = Preprint.squarePatchMap x true ⟨p,h⟩ := by
  simp [guardedSquareCurve,guardedSquarePatch,h]

lemma guarded_square_curve_continuousAt {A : Type*} [TopologicalSpace A]
    (x : ℝ) (φ : A → TimePair) (a : A) (hφ : ContinuousAt φ a)
    (hlevel : ∀ᶠ s in 𝓝 a, (φ s).2^2 = Preprint.squareQuartic x (φ s).1)
    (hmap : Continuous (Preprint.squarePatchMap x true)) :
    ContinuousAt (fun s => guardedSquareCurve x (φ s)) a := by
  have heq : (fun s => (guardedSquarePatch x (φ s)).val) =ᶠ[𝓝 a] φ := by
    filter_upwards [hlevel] with s hs
    exact guarded_square_patch_value x (φ s) hs
  have hval : ContinuousAt (fun s => (guardedSquarePatch x (φ s)).val) a :=
    hφ.congr_of_eventuallyEq heq
  have hpatch : ContinuousAt (fun s => guardedSquarePatch x (φ s)) a :=
    Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr hval
  exact hmap.continuousAt.comp hpatch

lemma guarded_square_image_eq (x : ℝ) (p : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hlevel : squareLevel p = (x:ℂ)) :
    guardedSquareCurve x (squareQuarticCoordinates p) =
      Preprint.squarePatchMap x true (squareImagePatch x p hp hlevel) := by
  exact guarded_square_curve_of_level x _ (squareRadical_equation x p hp hlevel)

end HarperSquare.ProveWalk
