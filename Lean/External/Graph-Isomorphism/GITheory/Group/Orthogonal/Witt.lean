module

public import GITheory.Group.Orthogonal.Decompose

@[expose] public section

/-!
# Hyperbolic coordinates for nonsingular finite quadratic forms

For every prescribed number of pairs leaving at least one dimension,
split that many hyperbolic planes. In particular every dimension at
least five has an even number of pairs and at most four dimensions
left over. The decomposition is proved directly for the given form.
-/

namespace GI.Orthogonal

open ClassicalGroup Module
universe v
variable {F : Type*} {V : Type v} [Field F] [Finite F] [AddCommGroup V]
  [Module F V] [Finite V] {Q : QuadraticForm F V}

theorem split (hQ : Q.radical = ⊥) (n : ℕ) (hn : 2*n + 1 ≤ finrank F V) :
    ∃ (Z : Type v) (_ : AddCommGroup Z) (_ : Module F Z) (_ : Finite Z)
      (R : QuadraticForm F Z) (e : Space (Fin n) F Z ≃ₗ[F] V),
      R.radical = ⊥ ∧ finrank F V = 2*n + finrank F Z ∧
        ∀ x, Q (e x) = quadratic R x := by
  induction n generalizing V with
  | zero =>
    refine ⟨V,inferInstance,inferInstance,inferInstance,Q,empty F V,hQ,by simp,fun x => ?_⟩
    simp [quadratic,dotProduct,empty]
  | succ n ih =>
    obtain ⟨P⟩ := plane hQ (by omega)
    have hp := P.dimension
    obtain ⟨Z,_,_,_,R,e,hr,hd,he⟩ := ih (P.radical hQ) (by omega)
    let w := (peel n F Z).trans (((LinearEquiv.refl F (F × F)).prodCongr e).trans P.coords)
    refine ⟨Z,inferInstance,inferInstance,inferInstance,R,w,hr,by omega,fun x => ?_⟩
    change Q (P.coords ((peel n F Z x).1,e (peel n F Z x).2)) = _
    rw [P.value,peel_value]
    exact congrArg (_ + ·) (he _)

theorem paired (hQ : Q.radical = ⊥) (hn : 5 ≤ finrank F V) :
    ∃ (k : ℕ) (_ : NeZero k) (Z : Type v) (_ : AddCommGroup Z)
      (_ : Module F Z) (_ : Finite Z) (R : QuadraticForm F Z)
      (e : Space (Pair k) F Z ≃ₗ[F] V),
      R.radical = ⊥ ∧ finrank F V = 4*k + finrank F Z ∧ finrank F Z ≤ 4 ∧
        ∀ x, Q (e x) = quadratic R x := by
  let k := (finrank F V - 1) / 4
  have h₀ : 0 < k := by unfold k; omega
  have ht : 2 * (2*k) + 1 ≤ finrank F V := by unfold k; omega
  obtain ⟨Z,_,_,_,R,e,hr,hd,he⟩ := split hQ (2*k) ht
  let w : Pair k ≃ Fin (2*k) := Fintype.equivOfCardEq (by simp [Pair,two_mul])
  refine ⟨k,⟨h₀.ne'⟩,Z,inferInstance,inferInstance,inferInstance,R,
    (reindex w F Z).trans e,hr,by omega,?_,fun x => ?_⟩
  · unfold k at hd
    omega
  · exact (he _).trans (reindex_value w x)

end GI.Orthogonal
