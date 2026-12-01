import HarperSquare.WalkSteps.Alternation
import HarperSquare.StopProofs.TransferCalculus
import HarperSquare.StopProofs.Reciprocity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! §3.2: order the 2q simple physical zeros, alternate derivative
signs, and count elapsed-time slopes using their common nonzero factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter Set
namespace HarperSquare.WalkSteps

lemma phase_centered_injective : Set.InjOn phase (Ioc (-Real.pi) Real.pi) := by
  intro a ha b hb hab
  apply Circle.exp_injOn_Ioc (by linarith : Real.pi-(-Real.pi)≤2*Real.pi) ha hb
  exact Subtype.ext hab

lemma running_sign_count (f : Flux) (k t : ℝ) (hk : Real.sin k≠0)
    (hcard : (tickRoots f k t).card=2*f.q)
    (hroot : ∀ z∈tickRoots f k t,
      ‖z‖=1 ∧ D f (rapidity k) z=(t:ℂ) ∧ Dtheta f (rapidity k) z≠0)
    (hreal : ∀ θ : ℝ, (D f (rapidity k) (phase θ)).im=0)
    (hzero : ∀ θ : ℝ, (D f (rapidity k) (phase θ)).re=t ↔ phase θ∈tickRoots f k t) :
    ((tickRoots f k t).filter (fun z => 0<elapsedSlope f k z)).card=f.q ∧
    ((tickRoots f k t).filter (fun z => elapsedSlope f k z<0)).card=f.q := by
  classical
  let S := (tickRoots f k t).image Complex.arg
  have hphase (z : ℂ) (hz : z∈tickRoots f k t) : phase z.arg=z := by
    simpa only [(hroot z hz).1,Complex.ofReal_one,one_mul,phase] using
      Complex.norm_mul_exp_arg_mul_I z
  have harg : Set.InjOn Complex.arg (tickRoots f k t) := by
    intro z hz w hw he
    rw [← hphase z hz,← hphase w hw,he]
  have hS : S.card=2*f.q := by
    dsimp only [S]
    rw [Finset.card_image_of_injOn harg,hcard]
  let θ : Fin (2*f.q) → ℝ := S.orderEmbOfFin hS
  have hθ : StrictMono θ := (S.orderEmbOfFin hS).strictMono
  have hθmem (i : Fin (2*f.q)) : θ i∈S := (S.orderIsoOfFin hS i).property
  have hθbounds (i : Fin (2*f.q)) : θ i∈Ioc (-Real.pi) Real.pi := by
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (hθmem i)
    rw [← he]
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  have hθroot (i : Fin (2*f.q)) : phase (θ i)∈tickRoots f k t := by
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (hθmem i)
    rw [← he,hphase z hz]
    exact hz
  let E : Fin (2*f.q) → {z : ℂ // z∈tickRoots f k t} := fun i => ⟨phase (θ i),hθroot i⟩
  have hE : Function.Bijective E := by
    constructor
    · intro i j hij
      apply hθ.injective
      exact phase_centered_injective (hθbounds i) (hθbounds j) (congrArg Subtype.val hij)
    · intro z
      have hzarg : z.val.arg∈S := Finset.mem_image.mpr ⟨z.val,z.property,rfl⟩
      let i := (S.orderIsoOfFin hS).symm ⟨z.val.arg,hzarg⟩
      refine ⟨i,Subtype.ext ?_⟩
      have hi : θ i=z.val.arg := congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply _)
      exact (congrArg phase hi).trans (hphase z.val z.property)
  let F : ℝ → ℝ := fun a => (D f (rapidity k) (phase a)).re-t
  have hder (a : ℝ) : HasDerivAt F (Dtheta f (rapidity k) (phase a)).re a := by
    have hz : phase a≠0 := Complex.exp_ne_zero _
    have hd := ((StopProofs.D_z_analytic f (rapidity k) (phase a) hz).differentiableAt.hasDerivAt).comp a
      (StopProofs.phase_derivative id a differentiableAt_id)
    have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hd).sub_const t
    convert hr using 1
    · rfl
    · simp [Dtheta,mul_comm,mul_left_comm,mul_assoc]
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun a => (hder a).continuousAt)
  have hFroot (i : Fin (2*f.q)) : F (θ i)=0 := by
    dsimp [F]
    rw [(hzero (θ i)).mpr (hθroot i),sub_self]
  have hDreal (a : ℝ) : Dtheta f (rapidity k) (phase a)=
      ((Dtheta f (rapidity k) (phase a)).re:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using StopProofs.Dtheta_real f (rapidity k) a hreal
  have hderNe (i : Fin (2*f.q)) : deriv F (θ i)≠0 := by
    rw [(hder (θ i)).deriv]
    intro he
    apply (hroot _ (hθroot i)).2.2
    rw [hDreal,he]
    simp
  have hgap (i j : Fin (2*f.q)) (hij : j.val=i.val+1) :
      deriv F (θ i)*deriv F (θ j)<0 := by
    have hi : i<j := by exact Fin.lt_def.mpr (by omega)
    apply consecutive_derivatives F (θ i) (θ j) (hθ hi) hc.continuousOn
      (hFroot i) (hFroot j) ?_ (hderNe i) (hderNe j)
    intro a ha hFa
    have hab : a∈Ioc (-Real.pi) Real.pi :=
      ⟨lt_trans (hθbounds i).1 ha.1,le_trans ha.2.le (hθbounds j).2⟩
    have hz : phase a∈tickRoots f k t := (hzero a).mp (sub_eq_zero.mp hFa)
    have hpa : (phase a).arg=a := by
      apply phase_centered_injective ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩ hab
      exact hphase (phase a) hz
    have hamem : a∈S := by rw [← hpa]; exact Finset.mem_image.mpr ⟨phase a,hz,rfl⟩
    let m := (S.orderIsoOfFin hS).symm ⟨a,hamem⟩
    have hm : θ m=a := congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply _)
    have him : i<m := hθ.lt_iff_lt.mp (by rw [hm]; exact ha.1)
    have hmj : m<j := hθ.lt_iff_lt.mp (by rw [hm]; exact ha.2)
    have := Fin.lt_def.mp him
    have := Fin.lt_def.mp hmj
    omega
  -- Include the last-to-first pair across the angular cut: this is the
  -- cyclic alternation used in the paragraph preceding Proposition 3.1.
  let first : Fin (2*f.q) := ⟨0,by have := f.q_pos; omega⟩
  let last : Fin (2*f.q) := ⟨2*f.q-1,by have := f.q_pos; omega⟩
  have hperiod (a : ℝ) : phase (a+2*Real.pi)=phase a := by
    have hp : phase Real.pi= -1 := by simpa only [phase] using Complex.exp_pi_mul_I
    rw [StopProofs.phase_add,two_mul,StopProofs.phase_add,hp]
    norm_num
  have hextreme (a : ℝ) (ha : a∈Ioc (-Real.pi) Real.pi) (hz : F a=0) :
      θ first≤a ∧ a≤θ last := by
    have hr : phase a∈tickRoots f k t := (hzero a).mp (sub_eq_zero.mp hz)
    have har : (phase a).arg=a := by
      apply phase_centered_injective ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩ ha
      exact hphase (phase a) hr
    have hamem : a∈S := by rw [← har]; exact Finset.mem_image.mpr ⟨phase a,hr,rfl⟩
    let m := (S.orderIsoOfFin hS).symm ⟨a,hamem⟩
    have hm : θ m=a := congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply _)
    constructor
    · rw [← hm]; apply hθ.monotone; exact Fin.le_def.mpr (by dsimp [first]; omega)
    · rw [← hm]; apply hθ.monotone; exact Fin.le_def.mpr (by dsimp [last]; have := m.isLt; omega)
  have hwrap : deriv F (θ last)*deriv F (θ first)<0 := by
    have hderperiod : deriv F (θ first+2*Real.pi)=deriv F (θ first) := by
      rw [(hder _).deriv,(hder _).deriv,hperiod]
    rw [← hderperiod]
    apply consecutive_derivatives F (θ last) (θ first+2*Real.pi)
      (by linarith [(hθbounds first).1,(hθbounds last).2]) hc.continuousOn
      (hFroot last) (by dsimp only [F]; rw [hperiod]; exact hFroot first) ?_
      (hderNe last) (by rw [hderperiod]; exact hderNe first)
    intro a ha hz
    by_cases hab : a≤Real.pi
    · have hbounds : a∈Ioc (-Real.pi) Real.pi := ⟨by linarith [(hθbounds last).1,ha.1],hab⟩
      have hmax := (hextreme a hbounds hz).2
      linarith [ha.1]
    · have hbounds : a-2*Real.pi∈Ioc (-Real.pi) Real.pi :=
        ⟨by linarith,by linarith [ha.2,(hθbounds first).2]⟩
      have hz' : F (a-2*Real.pi)=0 := by
        have hp := hperiod (a-2*Real.pi)
        rw [show a-2*Real.pi+2*Real.pi=a by ring] at hp
        dsimp only [F] at hz ⊢
        rw [← hp]
        exact hz
      have hmin := (hextreme _ hbounds hz').1
      linarith [ha.2]
  have hcyclic := And.intro hgap hwrap
  let c : ℝ := -(4*f.q:ℝ)/Real.sin k
  have hc0 : c≠0 := div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast
    (mul_ne_zero (by decide : (4:ℕ)≠0) f.q_pos.ne'))) hk
  have hspeed (i : Fin (2*f.q)) : elapsedSlope f k (E i).val=c/deriv F (θ i) := by
    change -(4*f.q:ℝ)/Real.sin k * (1/Dtheta f (rapidity k) (phase (θ i))).re=c/deriv F (θ i)
    rw [hDreal,(hder (θ i)).deriv]
    simp only [c,one_div,one_mul,← Complex.ofReal_inv,Complex.ofReal_re,div_eq_mul_inv]
  let Q : (Fin f.q × Fin 2) ≃ Fin (2*f.q) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm f.q 2))
  let v : Fin f.q × Fin 2 → ℝ := fun i => elapsedSlope f k (E (Q i)).val
  have hv (j : Fin f.q) : v (j,0)*v (j,1)<0 := by
    have hq : (Q (j,1)).val=(Q (j,0)).val+1 := by simp [Q,finProdFinEquiv] <;> omega
    dsimp only [v]
    rw [hspeed,hspeed,div_mul_div_comm,← pow_two]
    exact div_neg_of_pos_of_neg (sq_pos_of_ne_zero hc0) (hcyclic.1 _ _ hq)
  have hcount (P : ℝ → Prop) [DecidablePred P] :
      ((tickRoots f k t).filter (fun z => P (elapsedSlope f k z))).card =
        (Finset.univ.filter (fun i => P (v i))).card := by
    symm
    apply Finset.card_bij (fun i _ => (E (Q i)).val)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(E (Q i)).property,(Finset.mem_filter.mp hi).2⟩
    · intro i hi j hj hij
      exact Q.injective (hE.injective (Subtype.ext hij))
    · intro z hz
      obtain ⟨i,hi⟩ := hE.surjective ⟨z,(Finset.mem_filter.mp hz).1⟩
      refine ⟨Q.symm i,?_,?_⟩
      · simp only [Finset.mem_filter,Finset.mem_univ,true_and,v,Q.apply_symm_apply,hi]
        exact (Finset.mem_filter.mp hz).2
      · simpa only [Q.apply_symm_apply] using congrArg Subtype.val hi
  exact ⟨(hcount (fun a => 0<a)).trans (by simpa using paired_positive_count v hv),
    (hcount (fun a => a<0)).trans (by simpa using paired_negative_count v hv)⟩

end HarperSquare.WalkSteps
