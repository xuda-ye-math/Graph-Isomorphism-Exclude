module

public import GIMachine.First.Affine.Upper.Batch
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# Building an ordered queue of row orbits

The fixed label description is length delimited. Each orbit receives
the same description and its own restricted table. The last conjunction
operand on the stack is the compressed acting subgroup. It is recovered
from the faithful columns of the current row table.
-/

namespace GI.RAM.First.Quartic.Tables

open GI.Tables Formula Affine.Upper

structure Batch where
  header : Bits
  table : Packet
  slice : Fin table.rows → Slice
  source : ∀ i, (slice i).source = table
  center : ∀ i, (slice i).job.center = i.val

namespace Batch

variable (y : Batch)

def input := Labels.pair y.header y.table.encode

def visit (i : Fin y.table.rows) := Labels.pair y.header (y.slice i).output

def pending := (List.finRange y.table.rows).flatMap fun i => Driver.frame (y.visit i)

noncomputable def initial := Driver.frame (seed y.table)

noncomputable def output := Driver.frame y.initial ++ y.pending

theorem transform : Labels.Transform input output := by
  intro α Γ e h
  have both := Labels.readPair (x := fun i => (e i).header)
    (y := fun i => (e i).table.encode) h
  have init := Listed.Pack.frame_word (seed_word (t := fun i => (e i).table) both.2)
  let n := fun i => (e i).table.rows
  let f := fun z : Σ i, Fin (n i) => (e z.1).slice z.2
  have ht : Word (Γ.bindFin n) (fun z => (f z).source.encode) :=
    (both.2.liftFin n).congr (fun z => congrArg Packet.encode ((e z.1).source z.2).symm)
  have hi : Num (Γ.bindFin n) (fun z => (f z).job.center) :=
    (Num.finIndex Γ n).congr (fun z => ((e z.1).center z.2).symm)
  have item := Labels.writePair (both.1.liftFin n) (Slice.word (y := f) ht hi)
  have pending := Word.tabulateFin (Restrict.rows_num (t := fun i => (e i).table) both.2)
    (f := fun i j => Driver.frame ((e i).visit j)) (Listed.Pack.frame_word item)
  refine (Listed.Pack.frame_word init).append (pending.congr fun i => ?_)
  rw [List.ofFn_eq_map]
  rfl

end Batch
end GI.RAM.First.Quartic.Tables
