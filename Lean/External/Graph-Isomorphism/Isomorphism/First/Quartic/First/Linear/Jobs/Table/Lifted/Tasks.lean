module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Traversal.Tasks
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Parse

@[expose] public section

/-!
# The three loop counters and the queue

The queue stores each pair of parent indices and a single trial
index. Its common header carries the previous row packet. Neither
the child packets nor their replies are known on entry.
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
open Abelian.Traversal (ticket tickets counters tickets_word ticket_size tickets_size)

variable {α : Type} {Γ : Context α}

namespace Round

variable {z : Ground} (u : Round z)

abbrev waiting := u.sent (tickets u.x.m u.x.L.reps.length)
abbrev received (D : z.At u.U) := queue u.packet u.slotHeader (u.x.replies D) []

theorem slot_eq (j : u.x.Slot) : u.slotHeader ++ ticket j = true :: pair u.packet (ticket j) := by
  simp only [slotHeader,pair,List.cons_append,List.append_nil]

end Round

theorem begin_queue {z : α → Ground} {u : ∀ i, Round (z i)}
    (k : Ready Γ z) (w : Word Γ (fun i => (u i).packet)) :
    Word Γ (fun i => (u i).waiting) := by
  have h := (parse (u := u) k w).visible
  exact Labelled.Interpreter.queued w ((Word.bit Γ true).append (writePair w (Word.const _ [])))
    (Word.const _ []) (tickets_word h.m h.reps)

end GI.Quartic.TableRAM.Lifted.Cover.Traversal


