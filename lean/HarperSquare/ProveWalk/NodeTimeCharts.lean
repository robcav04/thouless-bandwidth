import HarperSquare.ProveWalk.NodeLevel

/-! Proposition 6.5, Step 1: the actual square-root charts preserve
the level, so pulling back their Hamiltonian dual times and applying
the node-area identity gives the elapsed-time sum (6.4). -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

def nodeDifferential (a b : TimePair → ℂ) (p : TimePair) : TimePair →ₗ[ℂ] TimePair :=
  ((fderiv ℂ a p).prod (fderiv ℂ b p)).toLinearMap

lemma nodeDifferential_apply (a b : TimePair → ℂ) (p v : TimePair) :
    nodeDifferential a b p v = (fderiv ℂ a p v,fderiv ℂ b p v) := rfl

lemma node_level_differential (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (a b : TimePair → ℂ) (ha : AnalyticAt ℂ a p) (hb : AnalyticAt ℂ b p)
    (ha0 : a p ≠ 0) (hb0 : b p ≠ 0)
    (heq : (fun s => squareLevel (a s,b s)) =ᶠ[𝓝 p] (fun s => D f s.1 s.2/4)) :
    (squareDifferential (a p,b p)).comp (nodeDifferential a b p) = levelDifferential f p := by
  have hF := ha.differentiableAt.hasFDerivAt.prodMk hb.differentiableAt.hasFDerivAt
  have hQ := (squareLevel_analytic (a p,b p) ⟨ha0,hb0⟩).differentiableAt.hasFDerivAt.comp p hF
  have hD := (StopProofs.D_joint_differentiable f p.1 p.2 hp.1 hp.2).hasFDerivAt
  have hsource : HasFDerivAt (fun s : TimePair => D f s.1 s.2/4)
      ((1/4:ℂ) • fderiv ℂ (fun s : TimePair => D f s.1 s.2) p) p := by
    convert! hD.const_smul (1/4:ℂ) using 1
    funext s
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have he := (hQ.congr_of_eventuallyEq heq.symm).unique hsource
  apply LinearMap.ext
  intro v
  exact congrArg (fun L : TimePair →L[ℂ] ℂ => L v) he

lemma wedgeTime_pullback (α τ : TimePair →ₗ[ℂ] ℂ) (F : TimePair →ₗ[ℂ] TimePair)
    (v w : TimePair) : wedgeTime (α.comp F) (τ.comp F) v w = wedgeTime α τ (F v) (F w) := rfl

lemma pullback_square_time_form (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (a b : TimePair → ℂ) (ha : AnalyticAt ℂ a p) (hb : AnalyticAt ℂ b p)
    (ha0 : a p ≠ 0) (hb0 : b p ≠ 0)
    (heq : (fun s => squareLevel (a s,b s)) =ᶠ[𝓝 p] (fun s => D f s.1 s.2/4))
    (τ : TimePair →ₗ[ℂ] ℂ)
    (hτ : ∀ v w, wedgeTime (squareDifferential (a p,b p)) τ v w =
      Complex.I*logTwoForm (a p,b p) v w) (v w : TimePair) :
    wedgeTime (levelDifferential f p) (τ.comp (nodeDifferential a b p)) v w =
      Complex.I*logAreaVector a b p v w := by
  rw [← node_level_differential f p hp a b ha hb ha0 hb0 heq,wedgeTime_pullback,hτ]
  simp only [nodeDifferential_apply,logTwoForm,logAreaVector]
  ring

/-- Actual dual elapsed-time forms for all node square-root choices,
including both signs. On every tangent vector their sum is 2q times the
source time form. No physical circuit decomposition is used. -/
lemma actual_node_time_forms (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hlevel : D f p.1 p.2/4 = (x:ℂ))
    (hregular : levelDifferential f p ≠ 0)
    (η : Fin (2*f.q-1) → TimePair → ℂ) (hη : Preprint.NodeCharts f p η)
    (a b : Fin (2*f.q-1) → TimePair → ℂ)
    (hab : ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧
      a j p ≠ 0 ∧ b j p ≠ 0 ∧
      (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
        b j s/a j s = Preprint.axialGain f s.1 s.2 (η j s))) :
    ∃ τ : TimePair →ₗ[ℂ] ℂ, ∃ τp τm : Fin (2*f.q-1) → TimePair →ₗ[ℂ] ℂ,
      τ (Preprint.flowVelocity f p) = 1 ∧
      (∀ j, τp j (hamiltonianVelocity 1 (a j p,b j p) (squareDifferential (a j p,b j p))) = 1 ∧
        τm j (hamiltonianVelocity 1 (-a j p,-b j p) (squareDifferential (-a j p,-b j p))) = 1) ∧
      ∀ v, levelDifferential f p v = 0 →
        (∑ j, (τp j (nodeDifferential (a j) (b j) p v)+
          τm j (nodeDifferential (fun s => -a j s) (fun s => -b j s) p v))) = 2*(f.q:ℂ)*τ v := by
  classical
  have heqp := fun j => node_wrap_level_eventual f p hp η hη a b hab j
  have heqm : ∀ j, (fun s => squareLevel (-a j s,-b j s)) =ᶠ[𝓝 p]
      (fun s => D f s.1 s.2/4) := by
    intro j
    have hn : (fun s => squareLevel (-a j s,-b j s)) =ᶠ[𝓝 p]
        (fun s => squareLevel (a j s,b j s)) :=
      Eventually.of_forall (fun s => squareLevel_both_neg (a j s) (b j s))
    exact hn.trans (heqp j)
  have hlp : ∀ j, squareLevel (a j p,b j p) = (x:ℂ) :=
    fun j => (heqp j).eq_of_nhds.trans hlevel
  have hlm : ∀ j, squareLevel (-a j p,-b j p) = (x:ℂ) :=
    fun j => (heqm j).eq_of_nhds.trans hlevel
  choose τp hτp using (fun j => square_dual_time (a j p,b j p)
    ⟨(hab j).2.2.1,(hab j).2.2.2.1⟩ x hx (hlp j))
  choose τm hτm using (fun j => square_dual_time (-a j p,-b j p)
    ⟨neg_ne_zero.mpr (hab j).2.2.1,neg_ne_zero.mpr (hab j).2.2.2.1⟩ x hx (hlm j))
  have hq : (f.q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt f.q_pos)
  obtain ⟨τ,hτ,hτform⟩ := hamiltonian_dual_time (f.q:ℂ) hq p hp (levelDifferential f p) hregular
  refine ⟨τ,τp,τm,?_,?_,?_⟩
  · simpa only [hamiltonianVelocity_eq_flow f p hp] using hτ
  · intro j
    exact ⟨(hτp j).1,(hτm j).1⟩
  · intro v hv
    have hβ : ∀ j v w, wedgeTime (levelDifferential f p)
        ((τp j).comp (nodeDifferential (a j) (b j) p)) v w =
          Complex.I*logAreaVector (a j) (b j) p v w := by
      intro j v w
      exact pullback_square_time_form f p hp (a j) (b j) (hab j).1 (hab j).2.1
        (hab j).2.2.1 (hab j).2.2.2.1 (heqp j) (τp j) (hτp j).2 v w
    have hγ : ∀ j v w, wedgeTime (levelDifferential f p)
        ((τm j).comp (nodeDifferential (fun s => -a j s) (fun s => -b j s) p)) v w =
          Complex.I*logAreaVector (fun s => -a j s) (fun s => -b j s) p v w := by
      intro j v w
      exact pullback_square_time_form f p hp (fun s => -a j s) (fun s => -b j s)
        (hab j).1.neg (hab j).2.1.neg (neg_ne_zero.mpr (hab j).2.2.1)
        (neg_ne_zero.mpr (hab j).2.2.2.1) (heqm j) (τm j) (hτm j).2 v w
    exact node_time_sum f p hp η hη a b hab (levelDifferential f p) τ
      (fun j => (τp j).comp (nodeDifferential (a j) (b j) p))
      (fun j => (τm j).comp (nodeDifferential (fun s => -a j s) (fun s => -b j s) p))
      hregular hτform hβ hγ v hv

end HarperSquare.ProveWalk
