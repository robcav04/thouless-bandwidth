import HarperSquare.ProveExamples.Elementary

noncomputable section
open scoped Topology
open Set Filter Polynomial
namespace HarperSquare.ProveExamples

/-- The decreasing middle-root interval in Example 8.4. -/
theorem middle_unique (a b : ℝ) (ha : a ∈ Icc (-1:ℝ) 1)
    (hb : b ∈ Icc (-1:ℝ) 1) (he : a^3-6*a=b^3-6*b) : a=b := by
  have ha2 : a^2 ≤ 1 := (sq_le_one_iff_abs_le_one a).mpr (abs_le.mpr ha)
  have hb2 : b^2 ≤ 1 := (sq_le_one_iff_abs_le_one b).mpr (abs_le.mpr hb)
  have hab : a*b ≤ 1 := by nlinarith [sq_nonneg (a-b)]
  have hf : (a-b)*(a^2+a*b+b^2-6)=0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by nlinarith))

theorem middle_exists (x : ℝ) (hx : x ∈ band) :
    ∃ e : ℝ, e ∈ Ioo (-1:ℝ) 1 ∧ e^3-6*e=4*x := by
  have hv := intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1)
    (by fun_prop : ContinuousOn (fun e : ℝ => e^3-6*e) (Icc (-1) 1))
  have hx' : 4*x ∈ Icc ((1:ℝ)^3-6*1) ((-1:ℝ)^3-6*(-1)) := by
    constructor <;> dsimp [band] at hx <;> norm_num <;> linarith [hx.1,hx.2]
  obtain ⟨e,he,heq⟩ := hv hx'
  refine ⟨e,⟨?_,?_⟩,heq⟩
  · by_contra hh
    have ee : e = -1 := le_antisymm (le_of_not_gt hh) he.1
    rw [ee] at heq
    norm_num at heq
    linarith [hx.2]
  · by_contra hh
    have ee : e = 1 := le_antisymm he.2 (le_of_not_gt hh)
    rw [ee] at heq
    norm_num at heq
    linarith [hx.1]

def middle (x : ℝ) : ℝ := by
  classical
  exact if hx : x ∈ band then Classical.choose (middle_exists x hx) else 0

theorem middle_spec (x : ℝ) (hx : x ∈ band) :
    middle x ∈ Ioo (-1:ℝ) 1 ∧ (middle x)^3-6*middle x=4*x := by
  simpa only [middle, dif_pos hx] using Classical.choose_spec (middle_exists x hx)

theorem middle_zero : middle 0 = 0 := by
  have hh := middle_spec 0 (by constructor <;> norm_num)
  exact middle_unique _ 0 ⟨hh.1.1.le,hh.1.2.le⟩ (by constructor <;> norm_num)
    (by simpa using hh.2)

theorem middle_analytic : AnalyticOnNhd ℝ middle band := by
  intro x hx
  obtain ⟨heI,heq⟩ := middle_spec x hx
  have hP : (P thirdFlux).eval (middle x) = 4*x := by
    rw [third_polynomial]
    simp only [eval_mul, eval_X, eval_sub, eval_pow, eval_C]
    nlinarith [heq]
  have hd : (P thirdFlux).derivative.eval (middle x) ≠ 0 := by
    rw [third_polynomial]
    simp
    have he2 : (middle x)^2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨heI.1.le,heI.2.le⟩)
    nlinarith
  obtain ⟨b,hb0,hba,hbl⟩ := energy_local_inverse thirdFlux x (middle x) hP hd
  have hbI : ∀ᶠ y in 𝓝 x, b y ∈ Ioo (-1:ℝ) 1 := by
    apply hba.continuousAt.eventually
    rw [hb0]
    exact isOpen_Ioo.mem_nhds heI
  have he : b =ᶠ[𝓝 x] middle := by
    filter_upwards [hbI,hbl,isOpen_Ioo.mem_nhds hx] with y hby hpy hy
    obtain ⟨hey,heyq⟩ := middle_spec y hy
    apply middle_unique _ _ ⟨hby.1.le,hby.2.le⟩ ⟨hey.1.le,hey.2.le⟩
    rw [third_polynomial] at hpy
    simp only [eval_mul, eval_X, eval_sub, eval_pow, eval_C] at hpy
    nlinarith [hpy,heyq]
  exact hba.congr he

/-- Example 8.4: the three simple residues sum to zero, so twice the
negative middle residue is the whole positive density. -/
theorem middle_density (x : ℝ) (hx : x ∈ band) :
    g thirdFlux x = 6/(6-3*(middle x)^2) := by
  classical
  let e := middle x
  obtain ⟨heI,heq⟩ := middle_spec x hx
  change e ∈ Ioo (-1:ℝ) 1 at heI
  change e^3-6*e=4*x at heq
  have he2 : e^2 ≤ 1 := (sq_le_one_iff_abs_le_one e).mpr (abs_le.mpr ⟨heI.1.le,heI.2.le⟩)
  let d := Real.sqrt (24-3*e^2)
  have hd : d^2=24-3*e^2 := Real.sq_sqrt (by nlinarith)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd4 : 4 < d := by nlinarith
  let l := (-e-d)/2
  let r := (-e+d)/2
  have hl : l < -3/2 := by dsimp [l]; linarith [heI.1]
  have hr : 3/2 < r := by dsimp [r]; linarith [heI.2]
  have hle : l < e := by linarith [heI.1]
  have her : e < r := by linarith [heI.2]
  have hlr : l < r := hle.trans her
  have hsum : l+r = -e := by dsimp [l,r]; ring
  have hprod : l*r=e^2-6 := by dsimp [l,r]; nlinarith [hd]
  have hpoly : P thirdFlux-C (4*x) = (X-C l)*(X-C e)*(X-C r) := by
    apply Polynomial.funext
    intro z
    rw [third_polynomial]
    simp only [eval_sub,eval_mul,eval_X,eval_pow,eval_C]
    linear_combination (z^2-e*z)*hsum-(z-e)*hprod+heq
  have hder (z : ℝ) : (P thirdFlux).derivative.eval z =
      (z-e)*(z-r)+(z-l)*(z-r)+(z-l)*(z-e) := by
    have hh := congrArg (fun p : Polynomial ℝ => p.derivative.eval z) hpoly
    simp at hh
    linear_combination hh
  have hdl : (P thirdFlux).derivative.eval l=(l-e)*(l-r) := by rw [hder]; ring
  have hde : (P thirdFlux).derivative.eval e=(e-l)*(e-r) := by rw [hder]; ring
  have hdr : (P thirdFlux).derivative.eval r=(r-l)*(r-e) := by rw [hder]; ring
  have hlD : 0 < (l-e)*(l-r) := mul_pos_of_neg_of_neg (sub_neg.mpr hle) (sub_neg.mpr hlr)
  have heD : (e-l)*(e-r) < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hle) (sub_neg.mpr her)
  have hrD : 0 < (r-l)*(r-e) := mul_pos (sub_pos.mpr hlr) (sub_pos.mpr her)
  have hroots : levelRoots thirdFlux x = {l,e,r} := by
    ext z
    rw [energy_mem_levelRoots_iff thirdFlux (prop1_polynomial thirdFlux).2.1]
    have hh := congrArg (fun p : Polynomial ℝ => p.eval z) hpoly
    simp only [eval_sub,eval_C,eval_mul,eval_X] at hh
    rw [← sub_eq_zero,hh]
    simp [mul_eq_zero,sub_eq_zero,or_assoc]
  have hg : g thirdFlux x = 3/((l-e)*(l-r))-3/((e-l)*(e-r))+3/((r-l)*(r-e)) := by
    rw [g,hroots]
    simp [rootWeight,hdl,hde,hdr,abs_of_pos hlD,abs_of_neg heD,abs_of_pos hrD,
      ne_of_lt hle,ne_of_lt her,ne_of_lt hlr,show thirdFlux.q=3 from rfl]
    field_simp [sub_ne_zero.mpr hle.ne,sub_ne_zero.mpr hle.ne',
      sub_ne_zero.mpr her.ne,sub_ne_zero.mpr her.ne',
      sub_ne_zero.mpr hlr.ne,sub_ne_zero.mpr hlr.ne']
    <;> ring
  have hres : 1/((l-e)*(l-r))+1/((e-l)*(e-r))+1/((r-l)*(r-e))=0 := by
    field_simp [sub_ne_zero.mpr hle.ne,sub_ne_zero.mpr hle.ne',
      sub_ne_zero.mpr her.ne,sub_ne_zero.mpr her.ne',
      sub_ne_zero.mpr hlr.ne,sub_ne_zero.mpr hlr.ne']
    <;> ring
  have heder : (e-l)*(e-r)=3*e^2-6 := by
    rw [← hde,third_polynomial]
    simp
    ring
  change g thirdFlux x = 6/(6-3*e^2)
  calc
    _ = -6/((e-l)*(e-r)) := by rw [hg]; linear_combination 3*hres
    _ = _ := by rw [heder,show 3*e^2-6 = -(6-3*e^2) by ring,div_neg]; ring

end HarperSquare.ProveExamples

