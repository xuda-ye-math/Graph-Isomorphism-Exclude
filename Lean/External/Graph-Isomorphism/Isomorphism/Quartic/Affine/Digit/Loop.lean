module

public import Isomorphism.Quartic.Affine.Digit.Cursor

@[expose] public section

/-!
# Correctness of the bounded forward loop

The abstract recursion carries a proof that its current subgroup has
order below a power of two. This gives exactly the induction bound
needed for the forward loop with a right multiplier.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit.Cursor

open GI.Faithful GI.FiniteAlgebra.Dispatch GI.Vector.Affine.Frame.Restriction

variable {i : ℕ} {z : Case i} (E : GI.Vector.Affine.Short.Engine)

theorem loop_wire (k : ℕ) (t : z.r.Problem z.v)
    (sh : t.gens.length ≤ Fintype.card z.P ^ 2) (q : z.M.G) (hk : Nat.card t.S < 2^k) :
    wire ((step E)^[k] (.active t sh q : Cursor z)) =
      false :: Solvable.reply z.u (Result.shift (MonoidHom.id _) q
        (Problem.loop E z.hs k t hk).answer) := by
  induction k generalizing t q with
  | zero => exact False.elim (not_lt_of_ge (Nat.card_pos (α := t.S)) hk)
  | succ k ih =>
    rw [Function.iterate_succ_apply,step,Problem.loop]
    cases h : t.inspect z.hs with
    | fixed e =>
      rw [Function.iterate_fixed (finish_fixed E t sh q : step E (finish t sh q : Cursor z) = _) k]
      exact finish_wire t sh q e
    | moved w =>
      dsimp only
      split
      next hb =>
        conv_lhs => rw [hb,resume]
        rw [Function.iterate_fixed (show step E (.failed : Cursor z) = .failed by rfl) k]
        rfl
      next b hb =>
        have hd : Nat.card (t.next b).S < 2^k := by
          have hle := (t.smaller b w E hb).trans_lt hk
          rw [pow_succ] at hle
          omega
        conv_lhs => rw [hb,resume]
        refine (ih (t.next b) (z.M.domain.reduce_bound _) (b.rep.val * q) hd).trans ?_
        exact congrArg (fun s => false :: Solvable.reply z.u s)
          (shift_twice q b.rep.val (Problem.loop E z.hs k (t.next b) hd).answer).symm

def tape (z : Case i) (k : ℕ) := (step E)^[k] (initial z)

theorem tape_step (z : Case i) (k : ℕ) : tape E z (k+1) = step E (tape E z k) :=
  Function.iterate_succ_apply' _ _ _

theorem tape_zero (z : Case i) : wire (tape E z 0) = true :: z.live 1 := rfl

theorem tape_last (z : Case i) :
    wire (tape E z (Fintype.card z.P ^ 2 + 1)) = false :: z.output E := by
  unfold tape initial Case.output Problem.run
  rw [loop_wire,shift_one]

end GI.RAM.First.Quartic.Inflation.Affine.Digit.Cursor
