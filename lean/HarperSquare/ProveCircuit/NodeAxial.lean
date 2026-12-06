import HarperSquare.ProveCircuit.NodePolynomial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open Polynomial Set Filter
namespace HarperSquare.ProveCircuit
open HarperSquare.Preprint

/-- The printed cleared axial recurrence over an arbitrary coefficient
ring with total inverse and division. This lets the same finite recurrence
be compared in the rational field, function ring, and generic germs. -/
def rawCleared {R : Type*} [CommRing R] [Inv R] [Div R]
    (phases : ℕ → R) (a b : R) : ℕ → Polynomial R × Polynomial R
  | 0 => (0,1)
  | 1 => (C a-X,1)
  | n+2 =>
    let old := rawCleared phases a b (n+1)
    let plus := C b*X*old.2 + (X-C ((phases (n+1))⁻¹/a))*old.1
    (C b⁻¹*X*old.1 + (C a-C (phases (n+1))*X)*plus,plus)

lemma rawCleared_map {R S : Type*} [CommRing R] [Inv R] [Div R]
    [CommRing S] [Inv S] [Div S] (φ : R →+* S)
    (hi : ∀ r, φ r⁻¹ = (φ r)⁻¹) (hd : ∀ r s, φ (r/s) = φ r/φ s)
    (phases : ℕ → R) (a b : R) (n : ℕ) :
    ((rawCleared phases a b n).1.map φ,(rawCleared phases a b n).2.map φ) =
      rawCleared (fun j => φ (phases j)) (φ a) (φ b) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [rawCleared]
  | one => simp [rawCleared]
  | more n ih0 ih1 =>
    have h1 := congrArg Prod.fst ih1
    have h2 := congrArg Prod.snd ih1
    simp only [Prod.fst,Prod.snd] at h1 h2
    simp only [rawCleared,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_C,Polynomial.map_X,hi,hd,h1,h2]

lemma rawCleared_complex (phases : ℕ → ℂ) (a b : ℂ) (n : ℕ) :
    rawCleared phases a b n = clearedAxial phases a b n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 => simp only [rawCleared,clearedAxial,ih1]

abbrev rationalU : RationalPair := bivarCast (C X)
abbrev rationalZ : RationalPair := bivarCast X
abbrev rationalPhase (f : Flux) (j : ℕ) : RationalPair := bivarCast (C (C (omega f^j)))
def rationalNodePolynomial (f : Flux) : Polynomial RationalPair :=
  (rawCleared (rationalPhase f) (rationalU*rationalZ) (rationalZ/rationalU) f.q).1

def nodeFunctionPolynomial (f : Flux) : Polynomial (Point → ℂ) :=
  (rawCleared (fun j => fun _ : Point => omega f^j)
    (fun p : Point => p.1*p.2) (fun p : Point => p.2/p.1) f.q).1

lemma nodeFunctionPolynomial_eval (f : Flux) (p : Point) :
    (nodeFunctionPolynomial f).map (pointEval p) = nodePolynomial f p.1 p.2 := by
  have he := rawCleared_map (pointEval p) (fun _ => rfl) (fun _ _ => rfl)
    (fun j => fun _ : Point => omega f^j) (fun p : Point => p.1*p.2)
    (fun p : Point => p.2/p.1) f.q
  have h := congrArg Prod.fst he
  rw [rawCleared_complex] at h
  exact h

lemma rationalGermHom_inv (r : RationalPair) :
    rationalGermHom r⁻¹ = (rationalGermHom r)⁻¹ :=
  Germ.coe_eq.mpr (rationalValue_inv r)

lemma rationalGermHom_div (r s : RationalPair) :
    rationalGermHom (r/s) = rationalGermHom r/rationalGermHom s := by
  rw [div_eq_mul_inv,map_mul,rationalGermHom_inv,div_eq_mul_inv]

lemma rationalGermHom_u : rationalGermHom rationalU = Germ.ofFun (fun p : Point => p.1) := by
  apply Germ.coe_eq.mpr
  change ∀ᶠ p in rationalFilter, rationalValue (bivarCast (C X)) p = p.1
  simpa only [bivarEval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
    Polynomial.coe_evalRingHom,Polynomial.eval_X] using rationalValue_cast (C X)

lemma rationalGermHom_z : rationalGermHom rationalZ = Germ.ofFun (fun p : Point => p.2) := by
  apply Germ.coe_eq.mpr
  change ∀ᶠ p in rationalFilter, rationalValue (bivarCast X) p = p.2
  simpa only [bivarEval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X] using rationalValue_cast X

lemma rationalGermHom_phase (f : Flux) (j : ℕ) :
    rationalGermHom (rationalPhase f j) = Germ.ofFun (fun _ : Point => omega f^j) := by
  apply Germ.coe_eq.mpr
  change ∀ᶠ p in rationalFilter, rationalValue (bivarCast (C (C (omega f^j)))) p = omega f^j
  simpa only [bivarEval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
    Polynomial.coe_evalRingHom,Polynomial.eval_C] using rationalValue_cast (C (C (omega f^j)))

lemma rationalNodePolynomial_germ (f : Flux) :
    (rationalNodePolynomial f).map rationalGermHom =
      (nodeFunctionPolynomial f).map (Germ.coeRingHom rationalFilter) := by
  have hfield := rawCleared_map rationalGermHom rationalGermHom_inv rationalGermHom_div
    (rationalPhase f) (rationalU*rationalZ) (rationalZ/rationalU) f.q
  have hfun := rawCleared_map (Germ.coeRingHom rationalFilter) (fun _ => rfl) (fun _ _ => rfl)
    (fun j => fun _ : Point => omega f^j) (fun p : Point => p.1*p.2)
    (fun p : Point => p.2/p.1) f.q
  have hf := congrArg Prod.fst hfield
  have hg := congrArg Prod.fst hfun
  simp only [map_mul,rationalGermHom_div,rationalGermHom_u,rationalGermHom_z,
    rationalGermHom_phase] at hf
  exact hf.trans hg.symm

lemma rationalNodePolynomial_specialize (f : Flux) :
    ∀ᶠ p in rationalFilter, specialize (rationalNodePolynomial f) p = nodePolynomial f p.1 p.2 := by
  have h := polynomial_germ_eventually (polynomialLift (rationalNodePolynomial f)) (nodeFunctionPolynomial f)
    ((polynomialLift_germ _).trans (rationalNodePolynomial_germ f))
  simpa only [nodeFunctionPolynomial_eval] using h

end HarperSquare.ProveCircuit

