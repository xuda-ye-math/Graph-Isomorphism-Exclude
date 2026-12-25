module

public import GIMachine.First.Affine.Upper.Seed
public import GIMachine.First.Affine.Upper.SliceWord
public import GIMachine.First.Affine.Upper.Split
public import GIMachine.First.Listed.Pack.Word

@[expose] public section

/-!
# Preparing the ordered orbit sweep

The pending stack has one framed record per row, including repetitions
of the same orbit. A separate stack starts with the full subgroup
operand. Each record carries a copy of the fixed header of the sweep.
-/

namespace GI.RAM.First.Affine.Upper

open GI.Tables Formula

structure Batch where
  n : ℕ
  base : List (Faithful.Perm n)
  marks : List (List (Faithful.Perm n))
  adjusted : Packet
  table : Packet
  item : Fin table.rows → Slice
  source : ∀ i, (item i).source = table
  center : ∀ i, (item i).job.center = i.val

namespace Batch

variable (y : Batch)

def header :=
  Codec.nat.put y.n ++ (lists y.base y.marks ++
    (Codec.nat.put y.adjusted.encode.length ++ y.adjusted.encode))

def input := y.header ++ y.table.encode

def visit (i : Fin y.table.rows) := y.header ++ (y.item i).output

def pending := (List.finRange y.table.rows).flatMap fun i => Driver.frame (y.visit i)

noncomputable def initial := Driver.frame (seed y.adjusted)

def ports := Restrict.single input

theorem read : Word ports header ∧ Word ports (fun y => y.adjusted.encode) ∧
    Word ports (fun y => y.table.encode) := by
  have h := Restrict.input input
  obtain ⟨_,_,hu,ht⟩ := splitLists base marks (fun y => y.adjusted.encode)
    (fun y => y.table.encode) h
  exact ⟨(Restrict.before_word h ht).congr (fun _ => Restrict.before_append _ _),hu,ht⟩

theorem count : Num ports (fun y => y.table.rows) :=
  Restrict.rows_num (t := table) read.2.2

theorem initial_word : Word ports initial :=
  Listed.Pack.frame_word (seed_word (t := adjusted) read.2.1)

theorem visits : Word (ports.bindFin fun y => y.table.rows)
    (fun z => z.1.visit z.2) := by
  let n := fun y : Batch => y.table.rows
  let f := fun z : Σ y, Fin (n y) => z.1.item z.2
  have h : Word (ports.bindFin n) (fun z => (f z).source.encode) :=
    (read.2.2.liftFin n).congr (fun z => congrArg Packet.encode (z.1.source z.2).symm)
  have hi : Num (ports.bindFin n) (fun z => (f z).job.center) :=
    (Num.finIndex ports n).congr (fun z => (z.1.center z.2).symm)
  exact (read.1.liftFin n).append (Slice.word (y := f) h hi)

theorem pending_word : Word ports pending := by
  have h := Word.tabulateFin count (f := fun y i => Driver.frame (y.visit i))
    (Listed.Pack.frame_word visits)
  apply h.congr
  intro y
  rw [List.ofFn_eq_map]
  rfl

end Batch
end GI.RAM.First.Affine.Upper
