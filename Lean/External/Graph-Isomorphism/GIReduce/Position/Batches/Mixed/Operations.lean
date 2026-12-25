module

public import GIReduce.Position.Batches.Mixed.Descend

@[expose] public section

/-!
# Remaining group operations of the ordinary recursion

Linear transport uses a solvable group acting by a genuine linear
representation. The position equalizer computes intersections and the
subgroup descent computes the solvable subgroup. The direct linear
implementation below carries no efficiency guarantee.
-/

namespace GI.Position.Batches.Mixed

open GI.FiniteAlgebra.Transport Coupling

universe u

structure Operations (P : Type) (F : Type*) [Fintype P] [Field F] where
  linear : ∀ {S : Type} [Group S] [DecidableEq S] {V : Type u} [AddCommGroup V] [Module F V]
    (q : LinearQuestion F S V P), q.Reply

noncomputable def Operations.mathematical (P : Type) (F : Type*) [Fintype P] [Field F]
    [DecidableEq P] [DecidableEq F] : Operations.{u} P F where
  linear := fun q => q.directReply

end GI.Position.Batches.Mixed
