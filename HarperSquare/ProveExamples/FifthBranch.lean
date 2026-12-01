import HarperSquare.ProveExamples.FifthAlgebra
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Set Filter Polynomial
namespace HarperSquare.ProveExamples

def fifthC : ℝ := 5/2*(7+Real.sqrt 5)
def fifthF (e : ℝ) : ℝ := e^5-10*e^3+fifthC*e

theorem fifth_eval (e : ℝ) : (P twoFifths).eval e=fifthF e := by
  rw [fifth_polynomial]
  simp [fifthF,fifthC]

theorem fifth_derivative (e : ℝ) : (P twoFifths).derivative.eval e=5*e^4-30*e^2+fifthC := by
  rw [fifth_polynomial]
  simp [fifthC]
  ring

theorem fifth_constants : 2<Real.sqrt 5 ∧ Real.sqrt 5<9/4 ∧ 45/2<fifthC ∧ fifthC<185/8 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hn := Real.sqrt_nonneg (5:ℝ)
  dsimp [fifthC]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem fifth_interval_derivative (e : ℝ) (he : e∈Icc (Real.sqrt 2) (Real.sqrt 5)) :
    (P twoFifths).derivative.eval e<0 := by
  have he0 : 0≤e := (Real.sqrt_nonneg _).trans he.1
  have hlo : 2≤e^2 := by nlinarith [he.1,Real.sqrt_nonneg (2:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hhi : e^2≤5 := by nlinarith [he.2,Real.sqrt_nonneg (5:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr hhi)
  rw [fifth_derivative]
  nlinarith [fifth_constants.2.2.2]

theorem fifth_anti : StrictAntiOn fifthF (Icc (Real.sqrt 2) (Real.sqrt 5)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold fifthF; fun_prop)
  intro e he
  have hi : e∈Icc (Real.sqrt 2) (Real.sqrt 5) := interior_subset he
  have hd : deriv fifthF e=(P twoFifths).derivative.eval e := by
    have hh : fifthF=fun e => (P twoFifths).eval e := funext (fun e => (fifth_eval e).symm)
    rw [hh]
    exact ((P twoFifths).hasDerivAt e).deriv
  rw [hd]
  exact fifth_interval_derivative e hi

theorem fifth_endpoints : 4<fifthF (Real.sqrt 2) ∧ fifthF (Real.sqrt 5)< -4 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have h2pos : 1<Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have h5pos : 11/5<Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg (5:ℝ)]
  constructor
  · have he : fifthF (Real.sqrt 2)=Real.sqrt 2*(fifthC-16) := by
      dsimp [fifthF]
      linear_combination ((Real.sqrt 2)^3-8*Real.sqrt 2)*h2
    rw [he]
    have hc : 6<fifthC-16 := by linarith [fifth_constants.2.2.1]
    nlinarith [mul_pos (sub_pos.mpr h2pos) (sub_pos.mpr hc)]
  · have he : fifthF (Real.sqrt 5)=(25-15*Real.sqrt 5)/2 := by
      dsimp [fifthF,fifthC]
      linear_combination ((Real.sqrt 5)^3-5*Real.sqrt 5+5/2)*h5
    rw [he]
    linarith

theorem fifth_root_exists (x : ℝ) (hx : x∈band) :
    ∃ e : ℝ, e∈Ioo (Real.sqrt 2) (Real.sqrt 5) ∧ fifthF e=4*x := by
  have h25 : Real.sqrt 2≤Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)
  have hc : ContinuousOn fifthF (Icc (Real.sqrt 2) (Real.sqrt 5)) := by unfold fifthF; fun_prop
  have hbetween : 4*x∈Icc (fifthF (Real.sqrt 5)) (fifthF (Real.sqrt 2)) := by
    constructor <;> linarith [fifth_endpoints.1,fifth_endpoints.2,hx.1,hx.2]
  obtain ⟨e,he,hFe⟩ := intermediate_value_Icc' h25 hc hbetween
  refine ⟨e,⟨?_,?_⟩,hFe⟩
  · by_contra hh
    have hEq : e=Real.sqrt 2 := le_antisymm (le_of_not_gt hh) he.1
    rw [hEq] at hFe
    linarith [fifth_endpoints.1,hx.2]
  · by_contra hh
    have hEq : e=Real.sqrt 5 := le_antisymm he.2 (le_of_not_gt hh)
    rw [hEq] at hFe
    linarith [fifth_endpoints.2,hx.1]

def fifthInner (x : ℝ) : ℝ := by
  classical
  exact if hx : x∈band then Classical.choose (fifth_root_exists x hx) else 0

theorem fifth_inner_spec (x : ℝ) (hx : x∈band) :
    fifthInner x∈Ioo (Real.sqrt 2) (Real.sqrt 5) ∧ fifthF (fifthInner x)=4*x := by
  simpa only [fifthInner,dite_eq_left hx] using Classical.choose_spec (fifth_root_exists x hx)

theorem fifth_inner_analytic : AnalyticOnNhd ℝ fifthInner band := by
  intro x hx
  obtain ⟨hI,hF⟩ := fifth_inner_spec x hx
  have hP : (P twoFifths).eval (fifthInner x)=4*x := by rw [fifth_eval]; exact hF
  have hd := fifth_interval_derivative _ ⟨hI.1.le,hI.2.le⟩
  obtain ⟨b,hb0,hba,hbl⟩ := energy_local_inverse twoFifths x _ hP hd.ne
  have hbI : ∀ᶠ y in 𝓝 x, b y∈Ioo (Real.sqrt 2) (Real.sqrt 5) := by
    apply hba.continuousAt.eventually
    rw [hb0]
    exact isOpen_Ioo.mem_nhds hI
  have he : b=ᶠ[𝓝 x] fifthInner := by
    filter_upwards [hbI,hbl,isOpen_Ioo.mem_nhds hx] with y hy hpy hyband
    have hiy := fifth_inner_spec y hyband
    apply fifth_anti.injOn ⟨hy.1.le,hy.2.le⟩ ⟨hiy.1.1.le,hiy.1.2.le⟩
    rw [← fifth_eval,hpy,hiy.2]
  exact hba.congr he

theorem fifth_inner_zero : fifthInner 0=Real.sqrt ((5+Real.sqrt 5)/2) := by
  let a := Real.sqrt ((5+Real.sqrt 5)/2)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have ha : a^2=(5+Real.sqrt 5)/2 := Real.sq_sqrt (by positivity)
  have hI : a∈Icc (Real.sqrt 2) (Real.sqrt 5) := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),
      Real.sqrt_nonneg (2:ℝ),Real.sqrt_nonneg (5:ℝ),Real.sqrt_nonneg ((5+Real.sqrt 5)/2),fifth_constants.1,fifth_constants.2.1]
  have he := fifth_inner_spec 0 (by constructor <;> norm_num)
  apply fifth_anti.injOn ⟨he.1.1.le,he.1.2.le⟩ hI
  have hFa : fifthF a=0 := by
    dsimp [fifthF,fifthC]
    linear_combination a*(a^2+(Real.sqrt 5-15)/2)*ha+a*hs/4
  simpa [hFa] using he.2

/-- Remark 8.5: a positive root with negative derivative lies on the inner
positive branch. The interval bounds only isolate that printed branch. -/
theorem fifth_negative_positive (x e : ℝ) (hx : x∈band) (he : 0<e)
    (hroot : fifthF e=4*x) (hd : (P twoFifths).derivative.eval e<0) : e=fifthInner x := by
  let y := e^2
  have hy0 : 0≤y := sq_nonneg e
  have hder : 5*y^2-30*y+fifthC<0 := by rw [fifth_derivative] at hd; dsimp [y]; nlinarith [hd]
  let q := y^2-10*y+fifthC
  have hFe : fifthF e=e*q := by dsimp [fifthF,q,y]; ring
  have hlo : 2<y := by
    by_contra hbad
    have hy2 : y≤2 := le_of_not_gt hbad
    have hylo : 3/4<y := by nlinarith [fifth_constants.2.2.1,sq_nonneg y]
    have helo : 4/5<e := by dsimp [y] at hylo; nlinarith
    have hprod := mul_nonneg_of_nonpos_of_nonpos (show y-2≤0 by linarith) (show y-8≤0 by linarith)
    have hq : 13/2<q := by dsimp [q]; nlinarith [fifth_constants.2.2.1]
    have hbig : 4<e*q := by nlinarith [mul_pos (sub_pos.mpr helo) (sub_pos.mpr hq)]
    rw [← hFe,hroot] at hbig
    linarith [hx.2]
  have hhi : y<5 := by
    by_contra hbad
    have hy5 : 5≤y := le_of_not_gt hbad
    have hybound : y<21/4 := by
      by_contra hh
      have hybig : 21/4≤y := le_of_not_gt hh
      have hm := mul_nonneg (show 0≤y-21/4 by linarith) (show 0≤y-3/4 by linarith)
      nlinarith [fifth_constants.2.2.1]
    have hsquare : (y-5)^2<1/16 := by nlinarith
    have hq : q< -29/16 := by dsimp [q]; nlinarith [fifth_constants.2.2.2]
    have helo : 20/9<e := by dsimp [y] at hy5; nlinarith
    have hsmall : e*q< -4 := by
      have hm := mul_lt_mul_of_pos_left hq he
      nlinarith
    rw [← hFe,hroot] at hsmall
    linarith [hx.1]
  have hI : e∈Icc (Real.sqrt 2) (Real.sqrt 5) := by
    constructor <;> dsimp [y] at hlo hhi <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sq_sqrt (by norm_num : (0:ℝ)≤5),
        Real.sqrt_nonneg (2:ℝ),Real.sqrt_nonneg (5:ℝ)]
  have hi := fifth_inner_spec x hx
  apply fifth_anti.injOn hI ⟨hi.1.1.le,hi.1.2.le⟩
  rw [hroot,hi.2]

theorem fifth_odd (e : ℝ) : fifthF (-e)= -fifthF e := by dsimp [fifthF]; ring

theorem fifth_derivative_even (e : ℝ) :
    (P twoFifths).derivative.eval (-e)=(P twoFifths).derivative.eval e := by
  rw [fifth_derivative,fifth_derivative]
  ring

theorem fifth_negative_roots (x : ℝ) (hx : x∈band) (e : ℝ) (he : e∈levelRoots twoFifths x) :
    (P twoFifths).derivative.eval e<0 ↔ e=fifthInner x ∨ e= -fifthInner (-x) := by
  have hr : fifthF e=4*x := by
    rw [← fifth_eval]
    exact (energy_mem_levelRoots_iff _ (prop1_polynomial _).2.1 _ _).mp he
  have hmx : -x∈band := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  constructor
  · intro hd
    by_cases hp : 0<e
    · exact Or.inl (fifth_negative_positive x e hx hp hr hd)
    · have hn : e<0 := by
        have he0 : e≠0 := by intro hh; rw [hh,fifth_derivative] at hd; norm_num at hd; linarith [fifth_constants.2.2.1]
        exact lt_of_le_of_ne (le_of_not_gt hp) he0
      have hh := fifth_negative_positive (-x) (-e) hmx (by linarith)
        (by rw [fifth_odd,hr]; ring) (by rw [fifth_derivative_even]; exact hd)
      exact Or.inr (by linarith)
  · rintro (rfl|rfl)
    · have hi := (fifth_inner_spec x hx).1
      exact fifth_interval_derivative _ ⟨hi.1.le,hi.2.le⟩
    · rw [fifth_derivative_even]
      have hi := (fifth_inner_spec (-x) hmx).1
      exact fifth_interval_derivative _ ⟨hi.1.le,hi.2.le⟩

/-- The zero sum of the five residues in Remark 8.5, by interpolation of
1 and comparison of the coefficient of E⁴. -/
theorem fifth_residue_zero (x : ℝ) (hx : x∈band) :
    ∑ e ∈ levelRoots twoFifths x, (1/(P twoFifths).derivative.eval e)=0 := by
  classical
  let s := levelRoots twoFifths x
  let T := P twoFifths-C (4*x)
  have hcard : s.card=5 := (prop1_simple_roots twoFifths x hx).1
  have hdeg : T.degree=5 := by
    have hn : T.natDegree=5 := by rw [Polynomial.natDegree_sub_C,(prop1_polynomial twoFifths).2.1]; rfl
    rw [Polynomial.degree_eq_natDegree (ne_zero_of_natDegree_gt (n:=0) (by rw [hn]; norm_num)),hn]
    norm_num
  have hpdeg : (P twoFifths).degree=5 := by
    rw [Polynomial.degree_eq_natDegree (prop1_polynomial twoFifths).1.ne_zero,(prop1_polynomial twoFifths).2.1]
    rfl
  have hmon : T.Monic := by
    dsimp [T]
    rw [Polynomial.Monic,Polynomial.leadingCoeff_sub_of_degree_lt
      (lt_of_le_of_lt (Polynomial.degree_C_le) (by rw [hpdeg]; norm_num)),(prop1_polynomial twoFifths).1.leadingCoeff]
  have hpoly : T=Lagrange.nodal s id := by
    apply Polynomial.eq_of_degree_le_of_eval_index_eq s Function.injective_id.injOn
    · rw [hdeg,hcard]; norm_num
    · rw [hdeg,Lagrange.degree_nodal,hcard]; norm_num
    · rw [hmon.leadingCoeff,Lagrange.nodal_monic.leadingCoeff]
    · intro e he
      rw [Lagrange.eval_nodal_at_node he]
      dsimp [T]
      simp only [eval_sub,eval_C,sub_eq_zero]
      exact (prop1_simple_roots twoFifths x hx).2 e he |>.1
  have hder (e : ℝ) (he : e∈s) : (P twoFifths).derivative.eval e=∏ j ∈ s.erase e, (e-j) := by
    have hh := congrArg (fun p : Polynomial ℝ => p.derivative.eval e) hpoly
    simp only [T,derivative_sub,derivative_C,sub_zero] at hh
    rw [hh]
    simpa only [id_eq,Lagrange.eval_nodal] using
      Lagrange.eval_nodal_derivative_eval_node_eq (v:=id) he
  have hh := Lagrange.coeff_eq_sum (s:=s) (v:=id) (P:=(1:Polynomial ℝ))
    Function.injective_id.injOn (by rw [hcard]; norm_num)
  rw [hcard] at hh
  norm_num only [show 5-1=4 from rfl,coeff_one,ite_false,show (4:ℕ)≠0 by decide,eval_one,id_eq] at hh
  change (∑ e∈s,1/(P twoFifths).derivative.eval e)=0
  calc
    _=(∑ e∈s,1/(∏ j∈s.erase e,(e-j))) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hder e he]
    _=0 := hh.symm

theorem fifth_inner_deriv (x : ℝ) (hx : x∈band) :
    deriv fifthInner x=4/(P twoFifths).derivative.eval (fifthInner x) := by
  apply prop1_inverse_branch_first twoFifths fifthInner x (fifth_inner_analytic x hx).differentiableAt
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [fifth_eval]
  exact (fifth_inner_spec y hy).2

/-- Remark 8.5: discard the cancelling signed residue sum and retain twice
the two negative inner residues. -/
theorem fifth_density (x : ℝ) (hx : x∈band) :
    g twoFifths x= -5/2*(deriv fifthInner x+deriv fifthInner (-x)) := by
  classical
  let s := levelRoots twoFifths x
  let d : ℝ → ℝ := fun e => (P twoFifths).derivative.eval e
  let a := fifthInner x
  let b := -fifthInner (-x)
  have hmx : -x∈band := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hapos : 0<a := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).trans (fifth_inner_spec x hx).1.1
  have hbneg : b<0 := by
    have hh := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).trans (fifth_inner_spec (-x) hmx).1.1
    dsimp [b]
    linarith
  have hab : a≠b := by linarith
  have ha : a∈s := by
    apply (energy_mem_levelRoots_iff _ (prop1_polynomial _).2.1 _ _).mpr
    rw [fifth_eval]
    exact (fifth_inner_spec x hx).2
  have hb : b∈s := by
    apply (energy_mem_levelRoots_iff _ (prop1_polynomial _).2.1 _ _).mpr
    rw [fifth_eval,fifth_odd,(fifth_inner_spec (-x) hmx).2]
    ring
  have hfilter : s.filter (fun e => d e<0)={a,b} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨he,hd⟩
      exact (fifth_negative_roots x hx e he).mp hd
    · rintro (rfl|rfl)
      · exact ⟨ha,(fifth_negative_roots x hx a ha).mpr (Or.inl rfl)⟩
      · exact ⟨hb,(fifth_negative_roots x hx b hb).mpr (Or.inr rfl)⟩
  have hsigned : ∑ e ∈ s, 1/|d e| = (∑ e ∈ s,1/d e)-2*(∑ e ∈ s.filter (fun e => d e<0),1/d e) := by
    have hterm (e : ℝ) (he : e∈s) : 1/|d e|=1/d e-2*(if d e<0 then 1/d e else 0) := by
      have hn : d e≠0 := (prop1_simple_roots twoFifths x hx).2 e he |>.2
      by_cases hd : d e<0
      · rw [if_pos hd,abs_of_neg hd,div_neg]
        ring
      · rw [if_neg hd,abs_of_pos (lt_of_le_of_ne (le_of_not_gt hd) hn.symm)]
        ring
    calc
      _=∑ e∈s,(1/d e-2*(if d e<0 then 1/d e else 0)) := Finset.sum_congr rfl hterm
      _=_ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_filter]
  have hg : g twoFifths x=5*(∑ e∈s,1/|d e|) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    change 5/|d e|=5*(1/|d e|)
    ring
  rw [hg,hsigned]
  have hres : (∑ e ∈ s,1/d e)=0 := fifth_residue_zero x hx
  rw [hres,hfilter]
  simp only [Finset.sum_insert,Finset.mem_singleton,hab,not_false_eq_true,
    Finset.sum_singleton,zero_sub]
  rw [fifth_inner_deriv x hx,fifth_inner_deriv (-x) hmx]
  change 5*(-(2*(1/(P twoFifths).derivative.eval a+1/(P twoFifths).derivative.eval b)))=_
  dsimp [a,b]
  rw [fifth_derivative_even]
  ring

end HarperSquare.ProveExamples


