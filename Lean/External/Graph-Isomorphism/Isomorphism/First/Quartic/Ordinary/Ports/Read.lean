module

public import Isomorphism.First.Quartic.Ordinary.Ports.Primitives
public import Isomorphism.First.Quartic.Ordinary.Pairs.Packet
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# The four ordinary replay inputs

The two varying words are the source and the optional reply. Startup
writes the scale in unary. The original degree stays in its caller
register. The layer allowance is computed from the single-block
packet assembled from the internal presentation.
-/

namespace GI.Quartic.Large.Linear.Engine.Adapter

open GI.Faithful GI.Faithful.Ordinary GI.RAM GI.RAM.Formula
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} (x : α → Sample) (v y : α → Bits)

def context : Context α where
  Key := Fin 4
  val i j :=
    match i.val with
    | 0 => v j
    | 1 => y j
    | 2 => ones (x j).scale
    | _ => Codec.nat.put (x j).d

def port (i : Fin 4) := if i.val = 3 then 26 else i.val

theorem source : Word (context x v y) v := Word.input (context x v y) (0 : Fin 4)

theorem reply : Word (context x v y) y := Word.input (context x v y) (1 : Fin 4)

theorem degree : Num (context x v y) (fun i => (x i).d) := by
  have h : Word (context x v y) (fun i => Codec.nat.put (x i).d) := Word.input (context x v y) (3 : Fin 4)
  exact h.headField.congr fun i => by simpa using field_zero (x i).d []

theorem scale : Num (context x v y) (fun i => (x i).scale) := Word.input (context x v y) (2 : Fin 4)

theorem given (hp : Word (context x v y) (fun i => (x i).j.payload.encode)) :
    Given (context x v y) x := by
  have h := single_packet (x := x) hp
  have n : Num (context x v y) (fun i => (x i).t.measure) :=
    (Num.const _ 16).add h.length
  exact ⟨degree x v y,hp,scale x v y,(scale x v y).mul (First.Cap.fixed_power n 26)⟩

theorem framed (F : ∀ i, Frame (x i).j) :
    Given (context x (fun i => shortWord (F i)) y) x := by
  have h := source x (fun i => shortWord (F i)) y
  unfold shortWord FrameTable.Promotion.wrap at h
  exact given x _ y (Fields.split (Fields.split h).2).2

end GI.Quartic.Large.Linear.Engine.Adapter
