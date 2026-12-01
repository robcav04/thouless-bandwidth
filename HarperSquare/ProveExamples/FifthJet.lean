import HarperSquare.ProveExamples.FifthBranch

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Set Filter Polynomial
namespace HarperSquare.ProveExamples

def fifthDP : ℕ → Polynomial ℝ
  | 0 => (P twoFifths).derivative
  | n+1 => (fifthDP n).derivative

def fifthD (n : ℕ) (e : ℝ) : ℝ := (fifthDP n).eval e

def fifthR (n : ℕ) (e : ℝ) : ℝ :=
  match n with
  | 0 => e
  | 1 => 4/fifthD 0 e
  | 2 => -16*fifthD 1 e/fifthD 0 e^3
  | 3 => 64*(3*fifthD 1 e^2-fifthD 0 e*fifthD 2 e)/fifthD 0 e^5
  | 4 => -256*(15*fifthD 1 e^3-10*fifthD 0 e*fifthD 1 e*fifthD 2 e+
      fifthD 0 e^2*fifthD 3 e)/fifthD 0 e^7
  | 5 => 1024*(105*fifthD 1 e^4-105*fifthD 0 e*fifthD 1 e^2*fifthD 2 e+
      10*fifthD 0 e^2*fifthD 2 e^2+15*fifthD 0 e^2*fifthD 1 e*fifthD 3 e-
      fifthD 0 e^3*fifthD 4 e)/fifthD 0 e^9
  | _ => 0

/-- Coefficient reversion of P(E)=4x in Remark 8.5, written as successive
derivatives E'=4/P'(E). These are the inverse-series recurrence. -/
theorem fifth_R_deriv (n : ℕ) (hn : 1≤n ∧ n≤4) (e : ℝ) (he : fifthD 0 e≠0) :
    HasDerivAt (fifthR n) (fifthR (n+1) e*fifthD 0 e/4) e := by
  have hd (k : ℕ) : HasDerivAt (fifthD k) (fifthD (k+1) e) e := (fifthDP k).hasDerivAt e
  rcases hn with ⟨hn1,hn4⟩
  interval_cases n
  · convert! (hasDerivAt_const e (4:ℝ)).div (hd 0) he using 1 <;>
      (try funext t) <;> (try dsimp [fifthR]) <;> field_simp [he] <;> ring_nf <;> field_simp [he] <;> ring
  · have hN := (hd 1).const_mul (-16)
    convert! hN.div ((hd 0).pow 3) (pow_ne_zero _ he) using 1 <;>
      (try funext t) <;> (try dsimp [fifthR]) <;> field_simp [he] <;> ring_nf <;> field_simp [he] <;> ring
  · have hN := ((((hd 1).pow 2).const_mul 3).sub ((hd 0).mul (hd 2))).const_mul 64
    convert! hN.div ((hd 0).pow 5) (pow_ne_zero _ he) using 1 <;>
      (try funext t) <;> (try dsimp [fifthR]) <;> field_simp [he] <;> ring_nf <;> field_simp [he] <;> ring
  · have hN := (((((hd 1).pow 3).const_mul 15).sub
      ((((hd 0).mul (hd 1)).mul (hd 2)).const_mul 10)).add
      (((hd 0).pow 2).mul (hd 3))).const_mul (-256)
    convert! hN.div ((hd 0).pow 7) (pow_ne_zero _ he) using 1 <;>
      (try funext t) <;> (try dsimp [fifthR]) <;> field_simp [he] <;> ring_nf <;> field_simp [he] <;> ring

theorem fifth_inner_iterated (n : ℕ) (hn : n≤5) (x : ℝ) (hx : x∈band) :
    iteratedDeriv n fifthInner x=fifthR n (fifthInner x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      simpa [fifthR,fifthD,fifthDP] using fifth_inner_deriv x hx
    have hle : n≤4 := by omega
    have he : iteratedDeriv n fifthInner =ᶠ[𝓝 x] (fun y => fifthR n (fifthInner y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact ih (by omega) y hy
    rw [iteratedDeriv_succ,he.deriv_eq]
    have hi := (fifth_inner_spec x hx).1
    have hd : fifthD 0 (fifthInner x)≠0 :=
      (fifth_interval_derivative _ ⟨hi.1.le,hi.2.le⟩).ne
    have hh := (fifth_R_deriv n ⟨by omega,hle⟩ (fifthInner x) hd).comp x
      (fifth_inner_analytic x hx).differentiableAt.hasDerivAt
    change deriv (fifthR n ∘ fifthInner) x=fifthR (n+1) (fifthInner x)
    rw [hh.deriv,fifth_inner_deriv x hx]
    change fifthR (n+1) (fifthInner x)*fifthD 0 (fifthInner x)/4*
      (4/fifthD 0 (fifthInner x))=fifthR (n+1) (fifthInner x)
    field_simp [hd]

/-- Remark 8.5: the fifth inverse-series coefficient at the inner root. -/
theorem fifth_inverse_coefficient : taylor fifthInner 5= -(79+5*Real.sqrt 5)/15625 := by
  let s := Real.sqrt 5
  let a := Real.sqrt ((5+s)/2)
  have hs : s^2=5 := Real.sq_sqrt (by norm_num)
  have ha : a^2=(5+s)/2 := Real.sq_sqrt (by positivity)
  have ha4 : a^4=(15+5*s)/2 := by nlinarith [congrArg (fun z : ℝ => z^2) ha]
  have hs3 : s^3=5*s := by nlinarith [congrArg (fun z : ℝ => z*s) hs]
  have hs4 : s^4=25 := by nlinarith [congrArg (fun z : ℝ => z^2) hs]
  have hs5 : s^5=25*s := by nlinarith [congrArg (fun z : ℝ => z*s) hs4]
  have hd0 : fifthD 0 a= -20 := by
    rw [show fifthD 0 a=(P twoFifths).derivative.eval a from rfl,fifth_derivative]
    dsimp [fifthC]
    change 5*a^4-30*a^2+5/2*(7+s)= -20
    rw [ha4,ha]
    ring
  have hd1 : fifthD 1 a=10*a*(s-1) := by
    norm_num [fifthD,fifthDP,fifth_polynomial]
    linear_combination 20*a*ha
  have hd2 : fifthD 2 a=30*(3+s) := by
    norm_num [fifthD,fifthDP,fifth_polynomial]
    linear_combination 60*ha
  have hd3 : fifthD 3 a=120*a := by norm_num [fifthD,fifthDP,fifth_polynomial] <;> ring
  have hd4 : fifthD 4 a=120 := by norm_num [fifthD,fifthDP,fifth_polynomial]
  rw [taylor,fifth_inner_iterated 5 (by decide) 0 (by constructor <;> norm_num),fifth_inner_zero]
  change (120:ℝ)⁻¹*fifthR 5 a= -(79+5*s)/15625
  rw [fifthR,hd0,hd1,hd2,hd3,hd4]
  norm_num
  ring_nf
  simp only [ha4,ha]
  ring_nf
  simp only [hs5,hs4,hs3,hs]
  ring

/-- The coefficient identity c₄,₅=-25[x⁵]E₊ in Remark 8.5, obtained by
differentiating the two inner residues and their x↦-x symmetry. -/
theorem fifth_density_coefficient : taylor (g twoFifths) 4= -25*taylor fifthInner 5 := by
  have hA := fifth_inner_analytic 0 (by constructor <;> norm_num)
  have hD := hA.deriv
  have hN : AnalyticAt ℝ (fun x => deriv fifthInner (-x)) 0 :=
    hD.comp_of_eq analyticAt_id.neg (by simp)
  have he : g twoFifths =ᶠ[𝓝 (0:ℝ)] (fun x => -5/2*(deriv fifthInner x+deriv fifthInner (-x))) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ)∈band by constructor <;> norm_num)] with x hx
    exact fifth_density x hx
  have hiter : iteratedDeriv 5 fifthInner 0=iteratedDeriv 4 (deriv fifthInner) 0 :=
    congrArg (fun h : ℝ → ℝ => h 0) (iteratedDeriv_succ' (n:=4) (f:=fifthInner))
  unfold taylor
  rw [he.iteratedDeriv_eq,iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add hD.contDiffAt hN.contDiffAt,iteratedDeriv_comp_neg,hiter]
  norm_num [smul_eq_mul]
  ring

end HarperSquare.ProveExamples

