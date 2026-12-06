import HarperSquare.RowProofs.Magnetic
import HarperSquare.RowProofs.Cuts

noncomputable section
open Matrix Module
namespace HarperSquare.RowProofs

structure TransverseFrame (f : Flux) (a b : ℝ) where
  Y : ℂ
  base : Fin f.q → ℂ
  base_ne : base ≠ 0
  left_eigen : base ᵥ* transverseShift f a b = Y • base

theorem exists_transverse_frame (f : Flux) (a b : ℝ) : Nonempty (TransverseFrame f a b) := by
  letI : Nonempty (Fin f.q) := ⟨⟨0,f.q_pos⟩⟩
  obtain ⟨Y,hY⟩ := Module.End.exists_eigenvalue (transverseShift f a b).transpose.toLin'
  obtain ⟨v,hv⟩ := hY.exists_hasEigenvector
  refine ⟨⟨Y,v,hv.2,?_⟩⟩
  have he := Module.End.mem_eigenspace_iff.mp hv.1
  simpa only [Matrix.toLin'_apply,Matrix.mulVec_transpose] using he

theorem inverse_power_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : A*B=1) (n : ℕ) : A^n*B^n=1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ A,pow_succ' B]
    calc
      _ = A^n*(A*B)*B^n := by simp only [mul_assoc]
      _ = 1 := by rw [h,Matrix.mul_one,ih]

theorem frame_power_eigen {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) (n : ℕ) :
    C.base ᵥ* (transverseShift f a b)^n = C.Y^n • C.base := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← Matrix.vecMul_vecMul,ih,Matrix.smul_vecMul,C.left_eigen,smul_smul,pow_succ]

theorem frame_Y_power {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) :
    C.Y^f.q = (-1:ℂ)^(f.q+1)*phase ((f.q:ℝ)*b)/phase a := by
  have h := frame_power_eigen C f.q
  rw [transverse_period,Matrix.vecMul_smul,Matrix.vecMul_one] at h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp C.base_ne
  have he := congrFun h j
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he hj
  exact (mul_right_cancel₀ hj he).symm

theorem frame_Y_unit {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) : ‖C.Y‖=1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg C.Y) (ne_of_gt f.q_pos)).mp
  rw [← norm_pow,frame_Y_power]
  simp [norm_div,norm_mul,norm_pow,phase,Complex.norm_exp]

theorem frame_Y_ne_zero {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) : C.Y ≠ 0 := by
  intro h
  have hn := frame_Y_unit C
  simp [h] at hn

theorem frame_wrap {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) :
    relativeWrap f C.Y = phase ((f.q:ℝ)*b)/phase a := by
  have hs : (-1:ℂ)^(f.q+1)*(-1)^(f.q+1)=1 := by rw [← mul_pow]; norm_num
  rw [relativeWrap,frame_Y_power]
  calc
    _ = ((-1:ℂ)^(f.q+1)*(-1)^(f.q+1))*(phase ((f.q:ℝ)*b)/phase a) := by ring
    _ = _ := by rw [hs,one_mul]

def frameRow {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) (n : ℕ) : Fin f.q → ℂ :=
  C.base ᵥ* (blockU f a)^n

theorem u_transverse_commutation (f : Flux) (a b : ℝ) :
    blockU f a*transverseShift f a b = omega f • (transverseShift f a b*blockU f a) := by
  have hU := physical_u_unitary f a
  have hU' := mul_eq_one_comm.mp hU
  unfold transverseShift
  calc
    _ = (blockU f a*blockV f b)*(blockU f a).conjTranspose := by rw [mul_assoc]
    _ = (omega f • (blockV f b*blockU f a))*(blockU f a).conjTranspose := by rw [physical_weyl]
    _ = omega f • blockV f b := by rw [Matrix.smul_mul,mul_assoc,hU',Matrix.mul_one]
    _ = _ := by rw [mul_assoc,hU,Matrix.mul_one]

theorem frame_row_eigen {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) (n : ℕ) :
    frameRow C n ᵥ* transverseShift f a b = (omega f^n*C.Y) • frameRow C n := by
  unfold frameRow
  rw [Matrix.vecMul_vecMul,
    skew_commute_power _ _ _ (u_transverse_commutation f a b),
    Matrix.vecMul_smul,← Matrix.vecMul_vecMul,C.left_eigen,Matrix.smul_vecMul,smul_smul]

theorem frame_row_ne {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) (n : ℕ) :
    frameRow C n ≠ 0 := by
  intro h
  have hu := mul_eq_one_comm.mp (physical_u_unitary f a)
  have hh := congrArg (fun v => v ᵥ* (blockU f a).conjTranspose^n) h
  simp only [frameRow,Matrix.vecMul_vecMul,inverse_power_product _ _ hu,
    Matrix.vecMul_one,Matrix.zero_vecMul] at hh
  exact C.base_ne hh

theorem frame_rows_independent {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) :
    LinearIndependent ℂ (fun i : Fin f.q => frameRow C i.val) := by
  apply Module.End.eigenvectors_linearIndependent' (transverseShift f a b).transpose.toLin'
    (fun i : Fin f.q => omega f^i.val*C.Y)
  · intro i j h
    apply Fin.ext
    exact (omega_primitive f).pow_inj i.isLt j.isLt (mul_right_cancel₀ (frame_Y_ne_zero C) h)
  · intro i
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,frame_row_ne C i.val⟩
    simpa only [Matrix.toLin'_apply,Matrix.mulVec_transpose] using frame_row_eigen C i.val

def rowFunctional {ι : Type*} [Fintype ι] (v : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun w := dotProduct v w
  map_add' x y := dotProduct_add _ _ _
  map_smul' c w := by simp [dotProduct_smul,smul_eq_mul]

def coordinate {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) (n : ℕ) (v : Fin f.q → ℂ) : ℂ :=
  dotProduct (frameRow C n) v

theorem coordinates_separate {f : Flux} {a b : ℝ} (C : TransverseFrame f a b)
    (v : Fin f.q → ℂ) (h : ∀ n < f.q, coordinate C n v = 0) : v=0 := by
  let B := basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin f.q => frameRow C i.val)
    (frame_rows_independent C) (by simp)
  have he : rowFunctional v = 0 := by
    apply B.ext
    intro i
    simpa [B,rowFunctional,coordinate,dotProduct_comm] using h i.val i.isLt
  classical
  funext i
  have hi := congrArg (fun F : (Fin f.q → ℂ) →ₗ[ℂ] ℂ => F (Pi.single i 1)) he
  simpa [rowFunctional] using hi

theorem frame_row_u {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) (n : ℕ) :
    frameRow C n ᵥ* blockU f a = frameRow C (n+1) := by
  simp only [frameRow,Matrix.vecMul_vecMul,pow_succ]

theorem frame_row_v {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) (n : ℕ) :
    frameRow C n ᵥ* blockV f b = (omega f^n*C.Y) • frameRow C (n+1) := by
  have he : blockV f b = transverseShift f a b*blockU f a := by
    rw [transverseShift,mul_assoc,physical_u_unitary,Matrix.mul_one]
  rw [he,← Matrix.vecMul_vecMul,frame_row_eigen,Matrix.smul_vecMul,frame_row_u]

theorem frame_row_u_star {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) (n : ℕ) :
    frameRow C (n+1) ᵥ* (blockU f a).conjTranspose = frameRow C n := by
  rw [← frame_row_u,Matrix.vecMul_vecMul,mul_eq_one_comm.mp (physical_u_unitary f a),
    Matrix.vecMul_one]

theorem frame_row_v_star {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) (n : ℕ) :
    frameRow C (n+1) ᵥ* (blockV f b).conjTranspose =
      (omega f^n*C.Y)⁻¹ • frameRow C n := by
  have he := congrArg (fun v => v ᵥ* (blockV f b).conjTranspose) (frame_row_v C n)
  rw [Matrix.vecMul_vecMul,mul_eq_one_comm.mp (physical_v_unitary f b),Matrix.vecMul_one,
    Matrix.smul_vecMul] at he
  have hn := mul_ne_zero (pow_ne_zero n (omega_ne_zero f)) (frame_Y_ne_zero C)
  calc
    _ = (omega f^n*C.Y)⁻¹ • ((omega f^n*C.Y) •
        (frameRow C (n+1) ᵥ* (blockV f b).conjTranspose)) := by
      rw [smul_smul,inv_mul_cancel₀ hn,one_smul]
    _ = _ := by rw [← he]

theorem coordinate_period {f : Flux} {a b : ℝ} (C : TransverseFrame f a b)
    (v : Fin f.q → ℂ) : coordinate C f.q v = phase a*coordinate C 0 v := by
  simp [coordinate,frameRow,physical_u_period,Matrix.vecMul_smul,smul_dotProduct,smul_eq_mul]

theorem swap_components (f : Flux) (A : Block f) (v : EndVector f) :
    (fun j => (swap f A).mulVec v (false,j)) = A.mulVec (fun j => v (true,j)) ∧
    (fun j => (swap f A).mulVec v (true,j)) = A.conjTranspose.mulVec (fun j => v (false,j)) := by
  classical
  constructor <;> funext j <;>
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,swap]

theorem coordinate_add {f : Flux} {a b : ℝ} (C : TransverseFrame f a b)
    (n : ℕ) (v w : Fin f.q → ℂ) :
    coordinate C n (v+w)=coordinate C n v+coordinate C n w := dotProduct_add _ _ _

theorem coordinate_smul {f : Flux} {a b : ℝ} (C : TransverseFrame f a b)
    (n : ℕ) (c : ℂ) (v : Fin f.q → ℂ) :
    coordinate C n (c • v)=c*coordinate C n v := by
  simp [coordinate,dotProduct_smul,smul_eq_mul]

theorem pulse_coordinates {f : Flux} {a b : ℝ} (C : TransverseFrame f a b)
    (A : Block f) (y : ℂ) (n : ℕ) (hfor : frameRow C n ᵥ* A=y • frameRow C (n+1))
    (hback : frameRow C (n+1) ᵥ* A.conjTranspose=y⁻¹ • frameRow C n)
    (k : ℝ) (v : EndVector f) :
    coordinate C n (fun j => (pulse f A k).mulVec v (false,j)) =
      (Real.cos (k/2):ℂ)*coordinate C n (fun j => v (false,j))+
      (Real.sin (k/2):ℂ)*Complex.I*y*coordinate C (n+1) (fun j => v (true,j)) ∧
    coordinate C (n+1) (fun j => (pulse f A k).mulVec v (true,j)) =
      (Real.cos (k/2):ℂ)*coordinate C (n+1) (fun j => v (true,j))+
      (Real.sin (k/2):ℂ)*Complex.I*y⁻¹*coordinate C n (fun j => v (false,j)) := by
  have hf := (swap_components f A v).1
  have hb := (swap_components f A v).2
  simp only [pulse,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  change coordinate C n ((Real.cos (k/2):ℂ) • (fun j => v (false,j))+
      ((Real.sin (k/2):ℂ)*Complex.I) • (fun j => (swap f A).mulVec v (false,j))) = _ ∧
    coordinate C (n+1) ((Real.cos (k/2):ℂ) • (fun j => v (true,j))+
      ((Real.sin (k/2):ℂ)*Complex.I) • (fun j => (swap f A).mulVec v (true,j))) = _
  rw [hf,hb]
  simp only [coordinate,dotProduct_add,dotProduct_smul,Matrix.dotProduct_mulVec,
    hfor,hback,smul_dotProduct,smul_eq_mul]
  constructor <;> ring

def channelEnds {f : Flux} {a b : ℝ} (C : TransverseFrame f a b)
    (v : EndVector f) (n : ℕ) : Fin 2 → ℂ :=
  ![coordinate C n (fun j => v (true,j)), -Complex.I*coordinate C n (fun j => v (false,j))]

theorem physical_local_action {f : Flux} {a b : ℝ} (C : TransverseFrame f a b)
    (k : ℝ) (v : EndVector f) (n : ℕ) :
    let P := localPulse k (omega f^n*C.Y)
    coordinate C n (fun j => (tick f a b k).mulVec v (false,j)) =
      P 0 0*(-Complex.I*coordinate C n (fun j => v (true,j)))+
      P 0 1*(-Complex.I*coordinate C (n+1) (fun j => v (false,j))) ∧
    coordinate C (n+1) (fun j => (tick f a b k).mulVec v (true,j)) =
      P 1 0*(-Complex.I*coordinate C n (fun j => v (true,j)))+
      P 1 1*(-Complex.I*coordinate C (n+1) (fun j => v (false,j))) := by
  have hU (w : EndVector f) := pulse_coordinates C (blockU f a) 1 n
    (by simpa using frame_row_u C n) (by simpa using frame_row_u_star C n) k w
  have hV (w : EndVector f) := pulse_coordinates C (blockV f b) (omega f^n*C.Y) n
    (frame_row_v C n) (frame_row_v_star C n) k w
  unfold tick
  simp only [← Matrix.mulVec_mulVec,Matrix.smul_mulVec]
  rw [(hU _).1,(hU _).2,(hV _).1,(hV _).2]
  have hs (e : Bool) : (fun j => ((-Complex.I) • (swap f 1).mulVec v) (e,j)) =
      (-Complex.I) • (fun j => v (!e,j)) := by
    funext j
    simp [site_swap_action]
  simp only [hs,coordinate_smul,Bool.not_false,Bool.not_true,inv_one,mul_one]
  dsimp [localPulse]
  constructor <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem channel_period {f : Flux} {a b : ℝ} (C : TransverseFrame f a b)
    (v : EndVector f) : channelEnds C v f.q = phase a • channelEnds C v 0 := by
  ext i
  fin_cases i <;> simp [channelEnds,coordinate_period,mul_comm,mul_left_comm]

theorem channel_eigen_equations {f : Flux} {a b : ℝ} (C : TransverseFrame f a b)
    (k : ℝ) (z : ℂ) (v : EndVector f) (hv : (tick f a b k).mulVec v=z • v) (n : ℕ) :
    let P := localPulse k (omega f^n*C.Y)
    Complex.I*z*channelEnds C v n 1 =
      -Complex.I*P 0 0*channelEnds C v n 0+P 0 1*channelEnds C v (n+1) 1 ∧
    z*channelEnds C v (n+1) 0 =
      -Complex.I*P 1 0*channelEnds C v n 0+P 1 1*channelEnds C v (n+1) 1 := by
  have h := physical_local_action C k v n
  rw [hv] at h
  change coordinate C n (z • (fun j => v (false,j))) = _ ∧
    coordinate C (n+1) (z • (fun j => v (true,j))) = _ at h
  simp only [coordinate_smul] at h
  dsimp [channelEnds] at *
  constructor
  · linear_combination (norm := (ring_nf; simp [Complex.I_sq])) h.1
  · linear_combination h.2

def shiftedFrame {f : Flux} {a b : ℝ} (C : TransverseFrame f a b) (m : ℕ) :
    TransverseFrame f a b where
  Y := omega f^m*C.Y
  base := frameRow C m
  base_ne := frame_row_ne C m
  left_eigen := frame_row_eigen C m

theorem shifted_coordinate {f : Flux} {a b : ℝ} (C : TransverseFrame f a b)
    (m : ℕ) (v : Fin f.q → ℂ) : coordinate (shiftedFrame C m) 0 v = coordinate C m v := by
  simp [coordinate,frameRow,shiftedFrame]

theorem exists_initial_channel {f : Flux} {a b : ℝ} (C : TransverseFrame f a b)
    (v : EndVector f) (hv : v ≠ 0) : ∃ m, channelEnds (shiftedFrame C m) v 0 ≠ 0 := by
  by_contra! h
  apply hv
  have ht : (fun j => v (true,j))=0 := by
    apply coordinates_separate C
    intro n hn
    have hh := congrFun (h n) 0
    simpa [channelEnds,shifted_coordinate] using hh
  have hf : (fun j => v (false,j))=0 := by
    apply coordinates_separate C
    intro n hn
    have hh := congrFun (h n) 1
    simpa [channelEnds,shifted_coordinate] using hh
  funext ⟨e,j⟩
  cases e
  · exact congrFun hf j
  · exact congrFun ht j

end HarperSquare.RowProofs
