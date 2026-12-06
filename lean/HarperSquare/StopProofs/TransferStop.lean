import HarperSquare.StopProofs.PathContinuant
import HarperSquare.StopProofs.TransferCalculus
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
open scoped Topology
open Matrix Polynomial Filter
namespace HarperSquare.StopProofs

def stopFrame (u z : ℂ) : Mat₂ ℂ := !![1,0;z,u⁻¹]
def stopFrameInv (u z : ℂ) : Mat₂ ℂ := !![1,0;-u*z,u]

lemma stopFrame_inverse (u z : ℂ) (hu : u≠0) :
    stopFrame u z*stopFrameInv u z=1 ∧ stopFrameInv u z*stopFrame u z=1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [stopFrame,stopFrameInv,Matrix.mul_apply,Fin.sum_univ_two,hu]

def resolvedRow (f : Flux) (v z E : ℂ) (j : ℕ) : Mat₂ ℂ :=
  !![E+v*(omega f^j-1)*z,1+omega f^j*v^2;
    (omega f^j)⁻¹-1+(1-omega f^j)*z^2,v*(1-omega f^j)*z]

lemma row_stop_frame (f : Flux) (u z : ℂ) (hu : u≠0) (hz : z≠0) (j : ℕ) :
    stopFrameInv u z*Frow f u z (-1) j*stopFrame u z=
      resolvedRow f u⁻¹ z (r u*(z+z⁻¹)) j := by
  have ho : omega f^j≠0 := pow_ne_zero _ (omega_ne_zero f)
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [stopFrame,stopFrameInv,Frow,rowOver,resolvedRow,r,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp [hu,hz,ho] <;> ring

lemma ordered_constant_frame (A : ℕ → Mat₂ ℂ) (B C : Mat₂ ℂ)
    (hBC : B*C=1) (hCB : C*B=1) (n : ℕ) :
    ordered (fun j => C*A j*B) n=C*ordered A n*B := by
  induction n with
  | zero => simp [ordered,hCB]
  | succ n ih =>
    rw [ordered,ih,ordered]
    calc
      _ = C*A n*(B*C)*ordered A n*B := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hBC]; simp [Matrix.mul_assoc]

def resolvedTrace (f : Flux) (p : ℂ × ℂ × ℂ) : ℂ :=
  (ordered (resolvedRow f p.1 p.2.1 p.2.2) f.q).trace

lemma D_resolvedTrace (f : Flux) (u z : ℂ) (hu : u≠0) (hz : z≠0) :
    D f u z=resolvedTrace f (u⁻¹,z,r u*(z+z⁻¹)) := by
  have hi := stopFrame_inverse u z hu
  unfold resolvedTrace
  rw [show resolvedRow f u⁻¹ z (r u*(z+z⁻¹))=
      (fun j => stopFrameInv u z*Frow f u z (-1) j*stopFrame u z) from
    funext (fun j => (row_stop_frame f u z hu hz j).symm)]
  rw [ordered_constant_frame _ _ _ hi.1 hi.2,Matrix.trace_mul_cycle,hi.1,Matrix.one_mul]
  rfl

lemma chord_square (f : Flux) (j : ℕ) :
    (chord f j:ℂ)^2=2-omega f^j-(omega f^j)⁻¹ := by
  have ho := omega_ne_zero f
  have hs : (starRingEnd ℂ) (omega f^j)=(omega f^j)⁻¹ := by
    simp only [map_pow,omega,phase_conj,inv_pow]
  have hn : (1-omega f^j)*(starRingEnd ℂ) (1-omega f^j)=(chord f j:ℂ)^2 := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,chord,Complex.ofReal_pow]
  rw [map_sub,map_one,hs] at hn
  have hj : omega f^j≠0 := pow_ne_zero _ ho
  field_simp [hj] at hn ⊢
  linear_combination -hn

lemma resolvedTrace_zero (f : Flux) (s E : ℂ) (hs : s=Complex.I ∨ s= -Complex.I) :
    resolvedTrace f (0,s,E)=((P f).map Complex.ofRealHom).eval E := by
  have hs2 : s^2= -1 := by rcases hs with rfl | rfl <;> simp
  have hrow : resolvedRow f 0 s E=pathRow (fun j => (chord f j:ℂ)) E := by
    funext j
    ext i l
    fin_cases i <;> fin_cases l <;> simp [resolvedRow,pathRow,hs2,chord_square] <;> ring
  exact (congrArg (fun A => (ordered A f.q).trace) hrow).trans (harper_pathTrace f E)

lemma resolvedTrace_analytic (f : Flux) (p : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ (resolvedTrace f) p := by
  have hv : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.1) p := analyticAt_fst
  have hz : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.1) p := analyticAt_fst.comp analyticAt_snd
  have he : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.2) p := analyticAt_snd.comp analyticAt_snd
  have hr : ∀ j i l, AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ =>
      resolvedRow f p.1 p.2.1 p.2.2 j i l) p := by
    intro j i l
    fin_cases i <;> fin_cases l <;> dsimp [resolvedRow]
    · exact he.add ((hv.mul analyticAt_const).mul hz)
    · exact analyticAt_const.add (analyticAt_const.mul (hv.pow 2))
    · exact analyticAt_const.add (analyticAt_const.mul (hz.pow 2))
    · exact (hv.mul analyticAt_const).mul hz
  have ho : ∀ n i l, AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ =>
      ordered (resolvedRow f p.1 p.2.1 p.2.2) n i l) p := by
    intro n
    induction n with
    | zero => intro i l; exact analyticAt_const
    | succ n ih =>
      intro i l
      change AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ =>
        (resolvedRow f p.1 p.2.1 p.2.2 n*ordered (resolvedRow f p.1 p.2.1 p.2.2) n) i l) p
      simp only [Matrix.mul_apply,Fin.sum_univ_two]
      exact ((hr n i 0).mul (ih 0 l)).add ((hr n i 1).mul (ih 1 l))
  unfold resolvedTrace Matrix.trace Matrix.diag
  simp only [Fin.sum_univ_two]
  exact (ho f.q 0 0).add (ho f.q 1 1)

def traceZ (f : Flux) (p : ℂ × ℂ × ℂ) : ℂ := fderiv ℂ (resolvedTrace f) p (0,1,0)
def traceE (f : Flux) (p : ℂ × ℂ × ℂ) : ℂ := fderiv ℂ (resolvedTrace f) p (0,0,1)

lemma traceZ_analytic (f : Flux) (p : ℂ × ℂ × ℂ) : AnalyticAt ℂ (traceZ f) p := by
  change AnalyticAt ℂ (fun p => (ContinuousLinearMap.apply ℂ ℂ ((0,1,0):ℂ × ℂ × ℂ))
    (fderiv ℂ (resolvedTrace f) p)) p
  exact ((ContinuousLinearMap.apply ℂ ℂ ((0,1,0):ℂ × ℂ × ℂ)).analyticAt _).comp
    (resolvedTrace_analytic f p).fderiv

lemma traceE_analytic (f : Flux) (p : ℂ × ℂ × ℂ) : AnalyticAt ℂ (traceE f) p := by
  change AnalyticAt ℂ (fun p => (ContinuousLinearMap.apply ℂ ℂ ((0,0,1):ℂ × ℂ × ℂ))
    (fderiv ℂ (resolvedTrace f) p)) p
  exact ((ContinuousLinearMap.apply ℂ ℂ ((0,0,1):ℂ × ℂ × ℂ)).analyticAt _).comp
    (resolvedTrace_analytic f p).fderiv

lemma traceE_zero (f : Flux) (s E : ℂ) (hs : s=Complex.I ∨ s= -Complex.I) :
    traceE f (0,s,E)=((P f).map Complex.ofRealHom).derivative.eval E := by
  have h := (resolvedTrace_analytic f (0,s,E)).differentiableAt.hasFDerivAt.comp_hasDerivAt E
    ((hasDerivAt_const E (0:ℂ)).prodMk ((hasDerivAt_const E s).prodMk (hasDerivAt_id E)))
  have heq : (fun E : ℂ => resolvedTrace f (0,s,E))=
      (fun E : ℂ => ((P f).map Complex.ofRealHom).eval E) := funext (resolvedTrace_zero f s · hs)
  change HasDerivAt (fun E : ℂ => resolvedTrace f (0,s,E)) (traceE f (0,s,E)) E at h
  rw [heq] at h
  exact h.unique (((P f).map Complex.ofRealHom).hasDerivAt E)

lemma D_derivative_resolved (f : Flux) (u z : ℂ) (hu : u≠0) (hz : z≠0) :
    deriv (D f u) z=traceZ f (u⁻¹,z,r u*(z+z⁻¹))+
      r u*(1-z⁻¹^2)*traceE f (u⁻¹,z,r u*(z+z⁻¹)) := by
  let p : ℂ × ℂ × ℂ := (u⁻¹,z,r u*(z+z⁻¹))
  let b := r u*(1-z⁻¹^2)
  have he : HasDerivAt (fun w : ℂ => r u*(w+w⁻¹)) b z := by
    convert ((hasDerivAt_id z).add ((hasDerivAt_id z).inv hz)).const_mul (r u) using 1 <;>
      simp only [b,id_eq,Pi.mul_apply,Pi.add_apply,Pi.inv_apply] <;> ring
  have h := (resolvedTrace_analytic f p).differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z u⁻¹).prodMk ((hasDerivAt_id z).prodMk he))
  have hd : HasDerivAt (fun w : ℂ => resolvedTrace f (u⁻¹,w,r u*(w+w⁻¹)))
      (traceZ f p+b*traceE f p) z := by
    convert h using 1
    · funext w
      rfl
    · change traceZ f p+b*traceE f p=fderiv ℂ (resolvedTrace f) p (0,1,b)
      rw [show ((0,1,b):ℂ × ℂ × ℂ)=(0,1,0)+b • (0,0,1) by ext <;> simp,
        map_add,map_smul]
      rfl
  have hevent : (fun w => D f u w)=ᶠ[𝓝 z]
      (fun w => resolvedTrace f (u⁻¹,w,r u*(w+w⁻¹))) :=
    (eventually_ne_nhds hz).mono (fun w hw => D_resolvedTrace f u w hu hw)
  exact (hd.congr_of_eventuallyEq hevent).deriv

end HarperSquare.StopProofs
