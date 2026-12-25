module

public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Source
public import Isomorphism.First.Quartic.Ordinary.Tape.Program
public import GIMachine.Graph.Rooted.Formula.Assign
public import GIMachine.Graph.Rooted.Formula.Field

@[expose] public section

/-!
# State of a layer replay

The prefix records replies in reverse chronological order on the
saved stack. The formula sees their chronological concatenation.
The full transcript bounds every prefix and is never an input port.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Source

open GI.RAM GI.RAM.Formula GI.Quartic.Large.Replay

variable {ok : Source → Prop} (x : Source)

abbrev scale := (Scales.mk x.d).W

def total := 2 + x.d + x.scale + x.v.length + x.log.length + (tape x.log).length

def saved (pre : List (Bits × Bits)) :=
  pre.foldl (fun w z => record z.2 w) (false :: x.v)

theorem saved_snoc (pre : List (Bits × Bits)) (z : Bits × Bits) :
    x.saved (pre ++ [z]) = record z.2 (x.saved pre) := by
  rw [saved,List.foldl_append]
  rfl

theorem saved_le {pre rem : List (Bits × Bits)} (h : pre ++ rem = x.log) :
    2 + x.d + x.scale + (x.saved pre).length ≤ x.total + 1 := by
  rw [saved,transcript_length,total,← h]
  simp only [tape,List.flatMap_append,List.length_append]
  omega

structure Cursor (ok : Source → Prop) where
  source : Source
  valid : ok source
  pre : List (Bits × Bits)
  rem : List (Bits × Bits)
  split : pre ++ rem = source.log

namespace Cursor

def context (ok : Source → Prop) : Formula.Context (Cursor ok) where
  Key := Fin 4
  val i j :=
    match i.val with
    | 0 => j.source.v
    | 1 => tape j.pre
    | 2 => ones j.source.scale
    | _ => Codec.nat.put j.source.d

def out (j : Cursor ok) := event j.source.answer j.rem

theorem formula (next : Next ok) : Word (context ok) out := by
  have hd : Word (context ok) (fun i => Codec.nat.put i.source.d) :=
    Word.input (context ok) (3 : Fin 4)
  exact next (x := Cursor.source) Cursor.pre Cursor.rem Cursor.valid Cursor.split
    (hd.headField.congr fun i => by simpa only [List.append_nil] using field_zero i.source.d [])
    (Word.input (context ok) (2 : Fin 4)) (Word.input (context ok) (0 : Fin 4))
    (Word.input (context ok) (1 : Fin 4))

theorem sizes (j : Cursor ok) (i : Fin 4) :
    ((context ok).val i j).length ≤ j.source.total - 1 := by
  have h := saved_le _ j.split
  have hv : j.source.v.length + (tape j.pre).length ≤ (j.source.saved j.pre).length :=
    tape_length _ _
  fin_cases i
  · change j.source.v.length ≤ _
    omega
  · change (tape j.pre).length ≤ _
    omega
  · change (ones j.source.scale).length ≤ _
    rw [ones_length]
    omega
  change (Codec.nat.put j.source.d).length ≤ _
  rw [Codec.nat_length,total]
  omega

end Cursor
end GI.Quartic.OrdinaryRAM.Regular.Layers.Source
