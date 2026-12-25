module

public import Isomorphism.First.Quartic.Ordinary.RowRank.Shape
public import GIReduce.Bound.Height.Joined.Quartic.Settled

@[expose] public section

/-!
# Meaning of a serialized rank test

The two semantic inclusion proofs justify choosing the ranks in the
compressed presentation. The request scripts themselves are independent
of these proofs.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment
open GI.RAM.Quartic.Aligned.Common

namespace Case

variable {r : Tables.Rates} (x : Case r)

abbrev round := Iteration.round x.A x.B x.u
  (x.R.firstTrial x.ord x.main x.estimates (x.s.contains x.w) x.A x.B (x.s.left_aligned x.w))
  (x.R.secondTrial x.ord x.main x.estimates (x.s.contains x.w) x.A x.B (x.s.right_aligned x.w))
  x.ord x.scope x.budget x.port.T x.fee

abbrev L (z : x.Packet) := x.port.output (x.left z)
abbrev V (z : x.Packet) := x.port.output (x.right z)
abbrev rank (z : x.Packet) := x.port.output (x.round z)

theorem round_log (z : x.Packet) :
    x.port.log (x.left z) ++ x.port.log (x.right z) = x.port.log (x.round z) := by
  simp only [Port.log,round,Iteration.round,Query.requests,Query.requests_bind,
    List.append_nil,List.map_append]

theorem rank_eq (z : x.Packet) :
    x.rank z = Iteration.decision x.A x.B x.u (z.turn (x.L z) (x.V z)) := by
  simp only [rank,Port.output,round,Iteration.round,Query.run,Query.run_bind]

variable (ht : x.port.T.Correct) (hp : x.port.T.Priced)
    (good : ∀ q : x.port.Task, q.val.Good (x.port.f q))
include ht hp good

theorem left_valid (z : x.Packet) : values (x.L z) ⊆ z.value.solutions := by
  have eq := (x.R.firstTrial x.ord x.main x.estimates (x.s.contains x.w) x.A x.B
    (x.s.left_aligned x.w) z).solve_exact x.ord x.scope x.budget x.port.T x.port.f
    (x.R.firstTrial_exact x.ord x.main x.estimates (x.s.contains x.w) x.A x.B
      (x.s.left_aligned x.w) (x.s.right_aligned x.w) z) ht hp (fun q _ => good q)
  exact eq.symm ▸ (fun _ h => h.1)

theorem right_valid (z : x.Packet) : values (x.V z) ⊆ z.value.solutions := by
  have eq := (x.R.secondTrial x.ord x.main x.estimates (x.s.contains x.w) x.A x.B
    (x.s.right_aligned x.w) z).solve_exact x.ord x.scope x.budget x.port.T x.port.f
    (x.R.secondTrial_exact x.ord x.main x.estimates (x.s.contains x.w) x.A x.B
      (x.s.left_aligned x.w) (x.s.right_aligned x.w) z) ht hp (fun q _ => good q)
  exact eq.symm ▸ (fun _ h => h.1)

theorem selection (z : x.Packet) :
    QuarticJoined.Choice.decideRanks (x.layout.select [] z.value (x.L z) (x.V z)) =
      x.wire.tagged (x.rank z) := by
  rw [x.rank_eq]
  exact (@QuarticJoined.Layout.select_eq x.layout [] x.u z
    (inferInstance : Finite x.row.source.Q) (inferInstance : DecidableEq x.row.source.Q)
    (x.L z) (x.V z) (x.left_valid ht hp good z) (x.right_valid ht hp good z)).trans
      (x.wire.decide_turn z (x.L z) (x.V z))

end Case

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

