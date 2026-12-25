module

public import GIMachine.First.Atom.Route.Coarse
public import GIMachine.First.Atom.Primitive.Choice

@[expose] public section

/-!
# Routing a single normal-piece request

The maximal block relation determines the branch. A strict drop in
the number of classes passes to the block algorithm. With no drop,
the maximal partition is discrete and the action is primitive.
-/

noncomputable section

namespace GI.RAM.First.Atom.Route.Job

open GI.Service

variable (j : Job)

instance points : Nontrivial j.v.X := j.v.D.nontrivial

def blocks : Partition j.v.D := j.v.D.blocks j.s j.hs

theorem proper : j.blocks.r ≠ ⊤ := (j.v.D.maximal j.s j.hs).proper

abbrev smaller := Fintype.card (Quotient j.blocks.r) < Fintype.card j.v.X

theorem primitive (hc : ¬j.smaller) : j.v.D.ρ.Primitive := by
  apply j.v.D.primitive_of_bot j.s j.hs
  by_contra hn
  apply hc
  unfold smaller blocks
  simpa only [Nat.card_eq_fintype_card] using RightAction.blocks_smaller hn

def route : Port j.v.n j.s.length :=
  if hc : j.smaller then Coarse.route j.v j.s j.hs j.blocks j.proper hc
  else Primitive.route j.v j.s j.hs (j.primitive hc)

theorem coarse_eq (hc : j.smaller) :
    j.v.D.piece j.s j.hs = Coarse.result j.v j.s j.hs j.blocks j.proper hc := by
  rw [piece_step]
  unfold Domain.step
  dsimp only
  unfold smaller blocks at hc
  rw [dite_eq_left hc]
  rfl

theorem primitive_eq (hc : ¬j.smaller) :
    j.v.D.piece j.s j.hs = Primitive.result j.v j.s j.hs (j.primitive hc) := by
  rw [piece_step]
  unfold Domain.step
  dsimp only
  unfold smaller blocks at hc
  rw [dite_eq_right hc]
  rfl

end GI.RAM.First.Atom.Route.Job
