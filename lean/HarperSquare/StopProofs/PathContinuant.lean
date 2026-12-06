import HarperSquare.EdgeSteps.EnergyPrerequisites

noncomputable section
open Matrix Polynomial
namespace HarperSquare.StopProofs

def pathPencil (w : ℕ → ℂ) (E : ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i=j then E else
    if i.val+1=j.val then -w (n-1-i.val) else
    if j.val+1=i.val then -w (n-1-j.val) else 0

@[simp] lemma pathPencil_zero_zero (w : ℕ → ℂ) (E : ℂ) (n : ℕ) :
    pathPencil w E (n+1) 0 0=E := by simp [pathPencil]

@[simp] lemma pathPencil_succ_succ (w : ℕ → ℂ) (E : ℂ) (n : ℕ) (i j : Fin n) :
    pathPencil w E (n+1) i.succ j.succ=pathPencil w E n i j := by
  have hi : n-(i.val+1)=n-1-i.val := by omega
  have hj : n-(j.val+1)=n-1-j.val := by omega
  simp [pathPencil,hi,hj]

@[simp] lemma pathPencil_zero_succ (w : ℕ → ℂ) (E : ℂ) (n : ℕ) (j : Fin n) :
    pathPencil w E (n+1) 0 j.succ=if j.val=0 then -w n else 0 := by
  by_cases hj : j.val=0 <;> simp [pathPencil,Fin.ext_iff,hj]

@[simp] lemma pathPencil_succ_zero (w : ℕ → ℂ) (E : ℂ) (n : ℕ) (i : Fin n) :
    pathPencil w E (n+1) i.succ 0=if i.val=0 then -w n else 0 := by
  by_cases hi : i.val=0 <;> simp [pathPencil,Fin.ext_iff,hi]

@[simp] lemma pathPencil_submatrix (w : ℕ → ℂ) (E : ℂ) (n : ℕ) :
    (pathPencil w E (n+1)).submatrix Fin.succ Fin.succ=pathPencil w E n := by
  ext i j
  exact pathPencil_succ_succ w E n i j

@[simp] lemma pathPencil_one_zero (w : ℕ → ℂ) (E : ℂ) (n : ℕ) :
    pathPencil w E (n+2) 1 0= -w (n+1) := by simp [pathPencil]

@[simp] lemma pathPencil_zero_one (w : ℕ → ℂ) (E : ℂ) (n : ℕ) :
    pathPencil w E (n+2) 0 1= -w (n+1) := by simp [pathPencil]

lemma pathPencil_minor (w : ℕ → ℂ) (E : ℂ) (n : ℕ) :
    ((pathPencil w E (n+2)).submatrix Fin.succ (1 : Fin (n+2)).succAbove).det=
      -w (n+1)*(pathPencil w E n).det := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  have hm : (((pathPencil w E (n+2)).submatrix Fin.succ
      (1 : Fin (n+2)).succAbove).submatrix Fin.succ Fin.succ)=pathPencil w E n := by
    ext i j
    simp
  simp [Matrix.submatrix_apply,hm]

lemma pathPencil_recurrence (w : ℕ → ℂ) (E : ℂ) (n : ℕ) :
    (pathPencil w E (n+2)).det=E*(pathPencil w E (n+1)).det-
      w (n+1)^2*(pathPencil w E n).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [pathPencil_minor]
  ring

def pathRow (w : ℕ → ℂ) (E : ℂ) (j : ℕ) : Mat₂ ℂ := !![E,1; -w j^2,0]

def pathTrace (w : ℕ → ℂ) (E : ℂ) (n : ℕ) : ℂ :=
  if n=0 then 1 else (ordered (pathRow w E) n).trace

@[simp] lemma pathTrace_zero (w : ℕ → ℂ) (E : ℂ) : pathTrace w E 0=1 := rfl
@[simp] lemma pathTrace_succ (w : ℕ → ℂ) (E : ℂ) (n : ℕ) :
    pathTrace w E (n+1)=(ordered (pathRow w E) (n+1)).trace := by simp [pathTrace]

lemma pathProduct_columns (w : ℕ → ℂ) (hw : w 0=0) (E : ℂ) (n : ℕ) (i : Fin 2) :
    ordered (pathRow w E) (n+1) i 0=E*ordered (pathRow w E) (n+1) i 1 := by
  induction n generalizing i with
  | zero => fin_cases i <;> simp [ordered,pathRow,hw]
  | succ n ih =>
    change (pathRow w E (n+1)*ordered (pathRow w E) (n+1)) i 0=
      E*(pathRow w E (n+1)*ordered (pathRow w E) (n+1)) i 1
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    rw [ih 0,ih 1]
    ring

lemma pathTrace_recurrence (w : ℕ → ℂ) (hw : w 0=0) (E : ℂ) (n : ℕ) :
    pathTrace w E (n+2)=E*pathTrace w E (n+1)-w (n+1)^2*pathTrace w E n := by
  cases n with
  | zero => simp [pathTrace,ordered,pathRow,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,hw,sub_eq_add_neg]
  | succ n =>
    simp only [Nat.succ_eq_add_one,pathTrace_succ]
    let M := ordered (pathRow w E) (n+1)
    change (pathRow w E (n+2)*(pathRow w E (n+1)*M)).trace=
      E*(pathRow w E (n+1)*M).trace-w (n+2)^2*M.trace
    have hc : M 0 0=E*M 0 1 := pathProduct_columns w hw E n 0
    simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.mul_apply,pathRow,
      Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      empty_val',zero_mul,mul_zero,add_zero,zero_add]
    rw [hc]
    ring

lemma pathPencil_det_trace (w : ℕ → ℂ) (hw : w 0=0) (E : ℂ) (n : ℕ) :
    (pathPencil w E n).det=pathTrace w E n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Matrix.det_unique,pathTrace,ordered,pathRow,Matrix.trace,Fin.sum_univ_two]
  | more n hn hn1 => rw [pathPencil_recurrence,hn,hn1,pathTrace_recurrence w hw]

lemma harper_pathPencil (f : Flux) (E : ℂ) :
    pathPencil (fun j => (chord f j:ℂ)) E f.q=
      (E • 1-(openPath f).map Complex.ofRealHom).submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  change pathPencil (fun j => (chord f j:ℂ)) E f.q i j=
    (E • (1:Block f)-(openPath f).map Complex.ofRealHom) (Fin.rev i) (Fin.rev j)
  have hrev : (Fin.rev i)=(Fin.rev j) ↔ i=j := by simp
  have hf : (Fin.rev j).val=(Fin.rev i).val+1 ↔ i.val=j.val+1 := by
    simp only [Fin.val_rev]
    omega
  have hb : (Fin.rev i).val=(Fin.rev j).val+1 ↔ j.val=i.val+1 := by
    simp only [Fin.val_rev]
    omega
  simp only [pathPencil,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    hrev,smul_eq_mul,mul_ite,mul_one,mul_zero,Matrix.map_apply,openPath,hf,hb]
  have hi : f.q-(i.val+1)=f.q-1-i.val := by omega
  have hj : f.q-(j.val+1)=f.q-1-j.val := by omega
  by_cases hij : i=j
  · subst j
    simp
  · by_cases h1 : i.val+1=j.val <;> by_cases h2 : j.val+1=i.val
    · omega
    · have hn : ¬i.val=j.val+1 := by omega
      simp only [if_neg hij,if_pos h1,if_neg hn,if_pos h1.symm,
        Complex.ofRealHom_eq_coe,Complex.ofReal_zero,Complex.ofReal_neg,zero_sub,neg_inj,Complex.ofReal_inj]
      congr 1
      simp only [Fin.val_rev]
      omega
    · simp only [if_neg hij,if_neg h1,if_pos h2,if_pos h2.symm,
        Complex.ofRealHom_eq_coe,Complex.ofReal_zero,Complex.ofReal_neg,zero_sub,neg_inj,Complex.ofReal_inj]
      congr 1
      simp only [Fin.val_rev]
      omega
    · have hn1 : ¬i.val=j.val+1 := by omega
      have hn2 : ¬j.val=i.val+1 := by omega
      simp only [if_neg hij,if_neg h1,if_neg h2,if_neg hn1,if_neg hn2,
        Complex.ofRealHom_eq_coe,Complex.ofReal_zero,sub_zero]

lemma harper_pathTrace (f : Flux) (E : ℂ) :
    (ordered (pathRow (fun j => (chord f j:ℂ)) E) f.q).trace=
      ((P f).map Complex.ofRealHom).eval E := by
  have hw : (fun j => (chord f j:ℂ)) 0=0 := by simp [chord]
  have htrace : pathTrace (fun j => (chord f j:ℂ)) E f.q=
      (ordered (pathRow (fun j => (chord f j:ℂ)) E) f.q).trace := by
    simp [pathTrace,f.q_pos.ne']
  rw [← htrace]
  rw [← pathPencil_det_trace _ hw,harper_pathPencil,Matrix.det_submatrix_equiv_self]
  rw [P,← Matrix.charpoly_map,Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]

end HarperSquare.StopProofs
