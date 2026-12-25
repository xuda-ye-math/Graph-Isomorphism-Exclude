module

public import GIMachine.First.Atom.Route.Job

@[expose] public section

/-!
# Unfolding a recursive call at its own degree

The iterator uses a bound strictly above the degree. Any two such
bounds produce the same piece, so a child can start with its own
degree bound even when its parent had several iterations to spare.
-/

namespace GI.RAM.First.Atom.Route

open GI.Service

theorem iterate_eq (k l : ℕ) :
    ∀ {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G] [Nontrivial G]
      (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
      (hk : Fintype.card X < k) (hl : Fintype.card X < l),
      Domain.iterate k D s hs hk = Domain.iterate l D s hs hl := by
  induction k generalizing l with
  | zero => intro G X _ _ _ _ _ D s hs hk; exact False.elim ((Nat.not_lt_zero _) hk)
  | succ k ih =>
    intro G X _ _ _ _ _ D s hs hk hl
    cases l with
    | zero => exact False.elim ((Nat.not_lt_zero _) hl)
    | succ l =>
      rw [Domain.iterate, Domain.iterate]
      apply congrArg (D.step s hs)
      funext H Y inst₁ inst₂ inst₃ inst₄ inst₅ E t ht h
      exact ih l E t ht _ _

def recursive (n : ℕ) : Smaller n := fun D s hs _ => D.piece s hs

theorem piece_step {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    [DecidableEq G] [Nontrivial G] (D : Domain G X) (s : List G) (hs : listGroup s = ⊤) :
    D.piece s hs = D.step s hs (recursive (Fintype.card X)) := by
  rw [Domain.piece, Domain.iterate]
  apply congrArg (D.step s hs)
  funext H Y inst₁ inst₂ inst₃ inst₄ inst₅ E t ht h
  exact iterate_eq _ (Fintype.card Y + 1) E t ht _ (Nat.lt_succ_self _)

end GI.RAM.First.Atom.Route
