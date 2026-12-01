import HarperSquare.ProveWalk.AxialSamples

/-! Proposition 6.1: the Landau pulse eigenmode supplies the
two scalar equations and hence the axial recurrence at every site. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Matrix
namespace HarperSquare.ProveWalk

lemma landau_pulse_block_components (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (v : EndVector f) (hv : (tick f a b k).mulVec v = z • v) :
    let u : ℂ := rapidity k
    let first : Fin f.q → ℂ := fun j => v (false,j)
    let second : Fin f.q → ℂ := fun j => v (true,j)
    (u • (z • first)-Complex.I • (z • (blockU f a).mulVec second) =
      (blockV f b).mulVec first-Complex.I • (u • second)) ∧
    (u • (z • second)-Complex.I • (z • (blockU f a).conjTranspose.mulVec first) =
      (blockV f b).conjTranspose.mulVec second-Complex.I • (u • first)) := by
  let u : ℂ := rapidity k
  let first : Fin f.q → ℂ := fun j => v (false,j)
  let second : Fin f.q → ℂ := fun j => v (true,j)
  let w : EndVector f := ((-Complex.I) • swap f 1).mulVec v
  have hwf : (fun j => w (false,j)) = (-Complex.I) • second := by
    funext j
    simp [w,second,Matrix.smul_mulVec,RowProofs.site_swap_action]
  have hws : (fun j => w (true,j)) = (-Complex.I) • first := by
    funext j
    simp [w,first,Matrix.smul_mulVec,RowProofs.site_swap_action]
  have hh := landau_pulse_equation f a b k hk z v hv
  rw [← Matrix.mulVec_mulVec] at hh
  change (u • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-
    Complex.I • swap f (blockU f a)).mulVec (z • v) =
    (u • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)+
      Complex.I • swap f (blockV f b)).mulVec w at hh
  constructor
  · ext j
    have h := congrFun hh (false,j)
    simp only [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
    rw [congrFun (RowProofs.swap_components f (blockU f a) v).1 j,
      congrFun (RowProofs.swap_components f (blockV f b) w).1 j,hws,
      Matrix.mulVec_smul,congrFun hwf j] at h
    simp only [Pi.smul_apply,smul_eq_mul] at h
    change u*(z*first j)-Complex.I*(z*(blockU f a).mulVec second j) =
      (blockV f b).mulVec first j-Complex.I*(u*second j)
    dsimp only [first,second] at h ⊢
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq])) h
  · ext j
    have h := congrFun hh (true,j)
    simp only [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
    rw [congrFun (RowProofs.swap_components f (blockU f a) v).2 j,
      congrFun (RowProofs.swap_components f (blockV f b) w).2 j,hwf,
      Matrix.mulVec_smul,congrFun hws j] at h
    simp only [Pi.smul_apply,smul_eq_mul] at h
    change u*(z*second j)-Complex.I*(z*(blockU f a).conjTranspose.mulVec first j) =
      (blockV f b).conjTranspose.mulVec second j-Complex.I*(u*first j)
    dsimp only [first,second] at h ⊢
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq])) h

/-- The two scalar equations displayed in the proof of Proposition 6.1,
now sampled at the actual j-th Landau site. -/
lemma sampled_landau_equations (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (v : EndVector f) (hv : (tick f a b k).mulVec v = z • v)
    (n : ℕ) :
    let u : ℂ := rapidity k
    let η := omega f^n*phase b
    let first := eastSample f a n (fun j => v (false,j))
    let second := eastSample f a n (fun j => v (true,j))
    let previous := eastSample f a n ((blockU f a).conjTranspose.mulVec (fun j => v (false,j)))
    let next := eastSample f a (n+1) (fun j => v (true,j))
    first = Complex.I*(z-η⁻¹/u)*second+(z/u)*previous ∧
    next = Complex.I*(η/z-u)*first+(u/z)*second := by
  have hh := landau_pulse_block_components f a b k hk z v hv
  have hfirst := congrArg (eastSample f a n) hh.1
  have hsecond := congrArg (eastSample f a n) hh.2
  simp only [map_sub,map_smul,smul_eq_mul,eastSample_shift,eastSample_north,
    eastSample_north_star] at hfirst hsecond
  have hu := (RowProofs.rapidity_controls k hk).1
  constructor
  · linear_combination (norm := (field_simp [hu,hz,Complex.I_ne_zero] <;> ring_nf <;> simp [Complex.I_sq]))
      (Complex.I*(rapidity k:ℂ))⁻¹*hsecond
  · linear_combination (norm := (field_simp [hu,hz,Complex.I_ne_zero] <;> ring_nf <;> simp [Complex.I_sq]))
      (-Complex.I*z)⁻¹*hfirst

def landauMode (f : Flux) (a k : ℝ) (v : EndVector f) (n : ℕ) : Fin 2 → ℂ :=
  ![eastSample f a n (fun j => v (true,j)),
    ((rapidity k:ℂ)/Complex.I)*eastSample f a n
      ((blockU f a).conjTranspose.mulVec (fun j => v (false,j)))]

lemma landauMode_step (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (v : EndVector f) (hv : (tick f a b k).mulVec v = z • v)
    (n : ℕ) :
    (landauTransferStep (rapidity k) z (omega f^n*phase b)).mulVec (landauMode f a k v n) =
      landauMode f a k v (n+1) := by
  have hh := sampled_landau_equations f a b k hk z hz v hv n
  have hu := (RowProofs.rapidity_controls k hk).1
  have he := landau_vector_update (rapidity k) z (omega f^n*phase b) _ _ _ _ hu hz hh.1 hh.2
  simpa only [landauMode,eastSample_unshift] using he

lemma landauMode_prefix (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (v : EndVector f) (hv : (tick f a b k).mulVec v = z • v)
    (n : ℕ) :
    (landauTransfer (omega f) n (rapidity k) z (phase b)).mulVec (landauMode f a k v 0) =
      landauMode f a k v n := by
  induction n with
  | zero => simp [landauTransfer,ordered]
  | succ n ih =>
    change (landauTransferStep (rapidity k) z (omega f^n*phase b)*
      landauTransfer (omega f) n (rapidity k) z (phase b)).mulVec (landauMode f a k v 0) = _
    rw [← Matrix.mulVec_mulVec,ih,landauMode_step f a b k hk z hz v hv n]

lemma landauMode_period (f : Flux) (a k : ℝ) (v : EndVector f) :
    landauMode f a k v f.q = phase a • landauMode f a k v 0 := by
  simp only [landauMode,eastSample_period]
  ext i
  fin_cases i <;> simp [mul_assoc,mul_comm,mul_left_comm]

lemma landauMode_initial_ne_zero (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (v : EndVector f) (hv : (tick f a b k).mulVec v = z • v)
    (hv0 : v ≠ 0) : landauMode f a k v 0 ≠ 0 := by
  intro hzero
  have hall : ∀ n, landauMode f a k v n = 0 := by
    intro n
    rw [← landauMode_prefix f a b k hk z hz v hv n,hzero,Matrix.mulVec_zero]
  have hs : (fun j => v (true,j)) = 0 := by
    apply eastSample_separates f a
    intro n hn
    simpa only [landauMode,Matrix.cons_val_zero,Pi.zero_apply] using congrFun (hall n) 0
  have hu := (RowProofs.rapidity_controls k hk).1
  have hcoef : (rapidity k:ℂ)/Complex.I ≠ 0 := div_ne_zero hu Complex.I_ne_zero
  have hfU : (blockU f a).conjTranspose.mulVec (fun j => v (false,j)) = 0 := by
    apply eastSample_separates f a
    intro n hn
    have hh := congrFun (hall n) 1
    simp only [landauMode,Matrix.cons_val_one,Matrix.cons_val_fin_one,Pi.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_left hcoef
  have hf : (fun j => v (false,j)) = 0 := by
    have he := congrArg (fun w => (blockU f a).mulVec w) hfU
    rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp (StopProofs.blockU_unitary f a),
      Matrix.one_mulVec,Matrix.mulVec_zero] at he
    exact he
  apply hv0
  funext ⟨e,j⟩
  cases e
  · exact congrFun hf j
  · exact congrFun hs j

/-- The actual physical eigenmode gives the east wrap as an eigenvalue
of the axial product, exactly as in Proposition 6.1. -/
lemma landau_trace_at_physical_root (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (hroot : (tick f a b k).charpoly.eval z = 0) :
    (landauTransfer (omega f) f.q (rapidity k) z (phase b)).trace =
      D f (rapidity k) z-(phase b)^f.q-((phase b)^f.q)⁻¹ := by
  obtain ⟨v,hv,hn⟩ := RowProofs.normalized_eigenvector (tick f a b k) z hroot
  have hv0 : v ≠ 0 := by intro he; simp [he] at hn
  have hu := (RowProofs.rapidity_controls k hk).1
  have hα : phase a ≠ 0 := Complex.exp_ne_zero _
  have he := (landauMode_prefix f a b k hk z hz v hv f.q).trans (landauMode_period f a k v)
  have ht := RowProofs.matrix2_trace_of_eigen _ (phase a) (phase a)⁻¹ hα
    (landauMode f a k v 0) (landauMode_initial_ne_zero f a b k hk z hz v hv hv0) he
    (by rw [landauTransfer_det _ _ _ _ _ hu hz,mul_inv_cancel₀ hα])
  have hr := hroot
  rw [prop6a_chambers f a b k hk z hz] at hr
  have hc : (z/r (rapidity k))^f.q ≠ 0 :=
    pow_ne_zero _ (div_ne_zero hz (RowProofs.rapidity_controls k hk).2.1)
  have hd := (mul_eq_zero.mp hr).resolve_left hc
  rw [energy_phase_nat_mul] at hd
  linear_combination ht-hd

end HarperSquare.ProveWalk
