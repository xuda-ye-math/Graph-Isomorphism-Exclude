module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Trace

@[expose] public section

/-!
# Scheduling one chief stage

The first instruction creates the ordered queue. The scheduler
pairs each slot with its child computation. The last instruction
reconstructs the parent problem and jumps to its continuation.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open GI.Vector.Homogeneous.Terminal
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled
open Abelian.Traversal (steps steps_pos steps_mono trial_steps pay bill)
open Abelian.Traversal (ticket tickets counters tickets_word ticket_size tickets_size)

namespace Round

variable {z : Ground} {N t : ℕ}
    (u : Round z) (D : z.At u.U)

theorem launch : machine z (u.p.entry u.B u.path) (.tail u.waiting) [] := by
  rw [u.begin_eq]
  exact initial (entry z) (complete z)
    (show low z u.packet (.tail u.waiting) [] from ⟨u,rfl,rfl,rfl⟩)

theorem finish : machine z (u.received D)
    (.tail ((u.parent D).entry u.U u.xs)) [] :=
  dispatch_finish (entry z) (complete z) u.packet u.slotHeader (u.x.replies D)
    ⟨⟨u,D⟩,rfl,rfl,rfl⟩

variable (h : Limits z N) (hn : u.p.n+1 ≤ N)
    (fit : Fits z N u.B u.path) (short : z.Short (B := u.U) D)
    (recurs : Route z N u.U u.xs D t)

include h hn fit short recurs

theorem continuation :
    Trace (machine z) (space N) (u.received D)
      (z.place.out (u.x.last D)) (z.place.log (u.x.last D)) (1 + steps u.x.m t) :=
  Trace.tail (queue_last (u.batch_bound h hn fit D short)) (u.finish D)
    (recurs (u.parent D) u.x.layer.kernel (u.parents hn))

theorem batch :
    Trace (machine z) (space N) u.waiting (z.place.out (u.x.last D))
      (z.place.log (u.x.sweep D) ++ z.place.log (u.x.last D))
      (u.x.m*u.x.m*u.x.L.reps.length*(2+(1+steps u.x.L.reps.length t)) +
        (1 + steps u.x.m t)) := by
  have run := scan (E := entry z) (F := complete z) u.packet u.slotHeader []
    ticket (u.x.reply D) (u.x.log D) (fun _ => 1 + steps u.x.L.reps.length t) u.x.slots
    (u.batch_bound h hn fit D short)
    (fun j _ => u.trial_trace j D h hn fit recurs)
    (u.continuation D h hn fit short recurs)
  rw [u.x.all_log,bill,Stage.slots,Abelian.Triples.length] at run
  exact run

theorem stage (ht : 1 ≤ t) :
    Trace (machine z) (space N) (u.p.entry u.B u.path)
      (z.place.out (u.x.full D)) (z.place.log (u.x.full D))
      (steps u.p.n (u.x.q^6*t)) := by
  have run := Trace.tail (h.entry u.p hn _ _ fit) u.launch (u.batch D h hn fit short recurs)
  have le := pay u.x.layer.count_le u.x.two ht
  rw [← u.x.count] at le
  have result := run.raise le
  change Trace _ _ _ (u.x.Work.out _) (u.x.Work.log _) _
  rw [u.x.full_out,u.x.full_log,← u.x.count]
  exact result

end Round

end GI.Quartic.TableRAM.Lifted.Cover.Traversal


