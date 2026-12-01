import HarperSquare.EdgeSteps.EnergyPrerequisites
import HarperSquare.RowProofs.PhysicalFrame
import HarperSquare.RowProofs.Frames

noncomputable section
open scoped ComplexConjugate
open Matrix Polynomial HarperSquare.RowProofs
namespace HarperSquare.ProveEdges

/-- The fixed transverse phase of Proposition 9.5, whose combined bond
at index zero has length 2 sin(π/(2q)). -/
def tiedY (f : Flux) : ℂ := -phase (Real.pi/f.q)

lemma tiedY_pow (f : Flux) : (tiedY f)^f.q = (-1:ℂ)^(f.q+1) := by
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have harg : (f.q:ℝ)*(Real.pi/f.q) = Real.pi := by field_simp
  have hp : phase (Real.pi/f.q)^f.q = -1 := by
    rw [← RowProofs.phase_nat_mul, harg, RowProofs.phase_pi]
  rw [tiedY, neg_eq_neg_one_mul, mul_pow, hp, pow_succ]

/-- Choosing a transverse eigenvector and shifting its orbit lets us
fix Y throughout the tied-wrap sweep, exactly as in Proposition 9.5. -/
lemma fixed_tied_frame (f : Flux) (γ : ℝ) :
    ∃ C : RowProofs.TransverseFrame f γ (γ/f.q), C.Y = tiedY f := by
  letI : NeZero f.q := ⟨f.q_pos.ne'⟩
  obtain ⟨C⟩ := RowProofs.exists_transverse_frame f γ (γ/f.q)
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have harg : (f.q:ℝ)*(γ/f.q) = γ := by field_simp
  have hY : C.Y^f.q = (-1:ℂ)^(f.q+1) := by
    rw [RowProofs.frame_Y_power, harg]
    exact mul_div_cancel_right₀ _ (RowProofs.phase_ne_zero γ)
  have hratio : (tiedY f/C.Y)^f.q = 1 := by
    rw [div_pow, tiedY_pow, hY, div_self (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0))]
  obtain ⟨m, _, hm⟩ := (omega_primitive f).eq_pow_of_pow_eq_one hratio
  refine ⟨RowProofs.shiftedFrame C m, ?_⟩
  change omega f^m*C.Y = tiedY f
  rw [hm]
  exact div_mul_cancel₀ _ (RowProofs.frame_Y_ne_zero C)

/-- Forward amplitude matrix, with the closing phase on the last bond.
The adjoint is added separately, retaining coincident entries at q=1,2. -/
def tiedForward (f : Flux) (γ : ℝ) : Block f := fun i j =>
  if j.val = (i.val+1)%f.q then
    (1+omega f^i.val*tiedY f)*(if i.val+1 < f.q then 1 else phase γ)
  else 0

def tiedBlock (f : Flux) (γ : ℝ) : Block f :=
  tiedForward f γ+(tiedForward f γ).conjTranspose

def nextSite (f : Flux) (i : Fin f.q) : Fin f.q :=
  ⟨(i.val+1)%f.q, Nat.mod_lt _ f.q_pos⟩

def prevSite (f : Flux) (i : Fin f.q) : Fin f.q :=
  if h : i.val = 0 then ⟨f.q-1, by have := f.q_pos; omega⟩
  else ⟨i.val-1, by have := i.isLt; omega⟩

lemma next_prev (f : Flux) (i : Fin f.q) : nextSite f (prevSite f i) = i := by
  apply Fin.ext
  unfold prevSite
  split_ifs with hi
  · simp only [nextSite]
    have hq : f.q-1+1 = f.q := by have := f.q_pos; omega
    simp [hq, hi]
  · simp only [nextSite]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt i.isLt]

lemma prev_next (f : Flux) (i : Fin f.q) : prevSite f (nextSite f i) = i := by
  apply Fin.ext
  unfold prevSite nextSite
  split_ifs with hi
  · change (i.val+1)%f.q = 0 at hi
    have hlast : i.val+1 = f.q := by
      by_contra hn
      have hlt : i.val+1 < f.q := by have := i.isLt; omega
      rw [Nat.mod_eq_of_lt hlt] at hi
      omega
    simp only []
    omega
  · change (i.val+1)%f.q ≠ 0 at hi
    have hlt : i.val+1 < f.q := by
      have hle : i.val+1 ≤ f.q := i.isLt
      by_contra hn
      have he : i.val+1 = f.q := by omega
      simp [he] at hi
    simp only [Nat.mod_eq_of_lt hlt]
    omega

lemma next_eq_iff (f : Flux) (i j : Fin f.q) : i = nextSite f j ↔ j = prevSite f i := by
  constructor
  · rintro rfl
    exact (prev_next f j).symm
  · rintro rfl
    exact (next_prev f i).symm

lemma tiedForward_apply (f : Flux) (γ : ℝ) (v : Fin f.q → ℂ) (i : Fin f.q) :
    (tiedForward f γ).mulVec v i =
      (1+omega f^i.val*tiedY f)*(if i.val+1 < f.q then 1 else phase γ)*v (nextSite f i) := by
  classical
  have he (j : Fin f.q) : tiedForward f γ i j =
      if j = nextSite f i then
        (1+omega f^i.val*tiedY f)*(if i.val+1 < f.q then 1 else phase γ) else 0 := by
    simp only [tiedForward, nextSite, Fin.ext_iff]
  simp [Matrix.mulVec, dotProduct, he]

lemma tiedBackward_apply (f : Flux) (γ : ℝ) (v : Fin f.q → ℂ) (i : Fin f.q) :
    (tiedForward f γ).conjTranspose.mulVec v i =
      star ((1+omega f^(prevSite f i).val*tiedY f)*
        (if (prevSite f i).val+1 < f.q then 1 else phase γ))*v (prevSite f i) := by
  classical
  have he (j : Fin f.q) : tiedForward f γ j i =
      if j = prevSite f i then
        (1+omega f^(prevSite f i).val*tiedY f)*
          (if (prevSite f i).val+1 < f.q then 1 else phase γ) else 0 := by
    unfold tiedForward
    have hiff : i.val = (j.val+1)%f.q ↔ j = prevSite f i := by
      change i.val = (nextSite f j).val ↔ _
      rw [← Fin.ext_iff, next_eq_iff]
    simp only [hiff]
    by_cases h : j = prevSite f i
    · simp only [if_pos h]
      subst j
      rfl
    · simp only [if_neg h]
  by_cases hs : (prevSite f i).val+1 < f.q <;>
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, he, hs, apply_ite]

def frameCoordinates {f : Flux} {a b : ℝ} (C : RowProofs.TransverseFrame f a b) :
    (Fin f.q → ℂ) →ₗ[ℂ] (Fin f.q → ℂ) where
  toFun v i := RowProofs.coordinate C i.val v
  map_add' v w := by ext i; exact RowProofs.coordinate_add C i.val v w
  map_smul' c v := by ext i; exact RowProofs.coordinate_smul C i.val c v

lemma frameCoordinates_injective {f : Flux} {a b : ℝ}
    (C : RowProofs.TransverseFrame f a b) : Function.Injective (frameCoordinates C) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  apply RowProofs.coordinates_separate C v
  intro n hn
  exact congrFun hv ⟨n, hn⟩

lemma frame_step {f : Flux} {γ b : ℝ} (C : TransverseFrame f γ b)
    (v : Fin f.q → ℂ) (i : Fin f.q) :
    coordinate C (i.val+1) v =
      (if i.val+1 < f.q then 1 else phase γ)*frameCoordinates C v (nextSite f i) := by
  by_cases hi : i.val+1 < f.q
  · simp [hi, frameCoordinates, nextSite, Nat.mod_eq_of_lt hi]
  · have he : i.val+1 = f.q := by have := i.isLt; omega
    simp [hi, frameCoordinates, nextSite, he, coordinate_period]

lemma frame_forward {f : Flux} {γ b : ℝ} (C : TransverseFrame f γ b)
    (hY : C.Y = tiedY f) (v : Fin f.q → ℂ) :
    frameCoordinates C ((blockU f γ+blockV f b).mulVec v) =
      (tiedForward f γ).mulVec (frameCoordinates C v) := by
  ext i
  rw [tiedForward_apply]
  change coordinate C i.val ((blockU f γ+blockV f b).mulVec v) = _
  have hf : coordinate C i.val ((blockU f γ+blockV f b).mulVec v) =
      (1+omega f^i.val*C.Y)*coordinate C (i.val+1) v := by
    simp only [coordinate, Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_mulVec,
      frame_row_u, frame_row_v, smul_dotProduct, smul_eq_mul]
    ring
  rw [hf, hY, frame_step]
  ring

lemma frame_backward {f : Flux} {γ b : ℝ} (C : TransverseFrame f γ b)
    (hY : C.Y = tiedY f) (v : Fin f.q → ℂ) :
    frameCoordinates C (((blockU f γ).conjTranspose+(blockV f b).conjTranspose).mulVec v) =
      (tiedForward f γ).conjTranspose.mulVec (frameCoordinates C v) := by
  ext i
  let j := prevSite f i
  let α := omega f^j.val*C.Y
  let u := if j.val+1 < f.q then (1:ℂ) else phase γ
  have hu : star u*u = 1 := by
    dsimp [u]
    split_ifs
    · simp
    · simp [Complex.star_def, Complex.conj_mul', phase, Complex.norm_exp]
  have hα : α⁻¹ = star α := by
    have hn : ‖α‖ = 1 := by
      dsimp [α]
      rw [norm_mul, norm_pow, (omega_primitive f).norm'_eq_one f.q_pos.ne', frame_Y_unit]
      simp
    exact Complex.inv_eq_conj hn
  have hb : coordinate C (j.val+1)
      (((blockU f γ).conjTranspose+(blockV f b).conjTranspose).mulVec v) =
      (1+α⁻¹)*coordinate C j.val v := by
    simp only [coordinate, Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_mulVec,
      frame_row_u_star, frame_row_v_star, smul_dotProduct, smul_eq_mul, α]
    ring
  rw [frame_step, show nextSite f j = i from next_prev f i] at hb
  change u*frameCoordinates C
      (((blockU f γ).conjTranspose+(blockV f b).conjTranspose).mulVec v) i =
      (1+α⁻¹)*frameCoordinates C v j at hb
  rw [tiedBackward_apply]
  change frameCoordinates C _ i = star ((1+omega f^j.val*tiedY f)*u)*frameCoordinates C v j
  calc
    _ = star u*(u*frameCoordinates C
          (((blockU f γ).conjTranspose+(blockV f b).conjTranspose).mulVec v) i) := by
      rw [← mul_assoc, hu, one_mul]
    _ = star u*((1+α⁻¹)*frameCoordinates C v j) := by rw [hb]
    _ = _ := by simp only [hα, star_mul, star_add, star_one, ← hY, α]; ring

/-- The fixed-coefficient amplitude block is the tied magnetic block in
the transverse basis of §2, including coincident bonds when q=1,2. -/
lemma tiedBlock_charpoly (f : Flux) (γ : ℝ) :
    (tiedBlock f γ).charpoly = (Hblock f γ (γ/f.q)).charpoly := by
  obtain ⟨C, hY⟩ := fixed_tied_frame f γ
  have hinter (v : Fin f.q → ℂ) :
      frameCoordinates C ((Hblock f γ (γ/f.q)).mulVec v) =
        (tiedBlock f γ).mulVec (frameCoordinates C v) := by
    have hH : Hblock f γ (γ/f.q) = (blockU f γ+blockV f (γ/f.q))+
        ((blockU f γ).conjTranspose+(blockV f (γ/f.q)).conjTranspose) := by
      unfold Hblock
      abel
    rw [hH, tiedBlock]
    simpa only [Matrix.add_mulVec, map_add] using
      congrArg₂ (fun x y : Fin f.q → ℂ => x+y) (frame_forward C hY v) (frame_backward C hY v)
  let e := LinearEquiv.ofBijective (frameCoordinates C)
    ⟨frameCoordinates_injective C, LinearMap.surjective_of_injective (frameCoordinates_injective C)⟩
  have he : e.conj (Matrix.toLin' (Hblock f γ (γ/f.q))) = Matrix.toLin' (tiedBlock f γ) := by
    apply LinearMap.ext
    intro v
    change e ((Hblock f γ (γ/f.q)).mulVec (e.symm v)) = (tiedBlock f γ).mulVec v
    have hh : e ((Hblock f γ (γ/f.q)).mulVec (e.symm v)) =
        (tiedBlock f γ).mulVec (e (e.symm v)) := hinter (e.symm v)
    simpa only [LinearEquiv.apply_symm_apply] using hh
  have hc := e.charpoly_conj (Matrix.toLin' (Hblock f γ (γ/f.q)))
  rw [he, Matrix.charpoly_toLin', Matrix.charpoly_toLin'] at hc
  exact hc

lemma tiedBlock_level (f : Flux) (γ E : ℝ) :
    (tiedBlock f γ).charpoly.eval (E:ℂ) = (((P f).eval E:ℝ):ℂ)-4*(Real.cos γ:ℂ) := by
  rw [tiedBlock_charpoly, prop1_chambers]
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have harg : (f.q:ℝ)*(γ/f.q) = γ := by field_simp
  rw [harg]
  simp only [← RowProofs.phase_neg]
  have hh : phase γ+phase (-γ) = 2*(Real.cos γ:ℂ) := by
    have he (t : ℝ) : phase t = (Real.cos t:ℂ)+(Real.sin t:ℂ)*Complex.I := by
      unfold phase
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [he γ, he (-γ), Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  linear_combination -2*hh

end HarperSquare.ProveEdges
