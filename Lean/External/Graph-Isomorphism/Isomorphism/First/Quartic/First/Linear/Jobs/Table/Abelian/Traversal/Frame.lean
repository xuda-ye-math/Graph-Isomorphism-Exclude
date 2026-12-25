module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Parent

@[expose] public section

/-!
# Packets for the remaining chief interval

A lower frame stores its current endpoint followed by the remaining
endpoints, each in the image numbering. The row packet stays in the
original numbering. An empty suffix selects the upper solver. The
two child forms use exactly the same suffix.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

abbrev Path (z : Ground r a) := List (List (Perm z.y.x.b))

def names (z : Ground r a) (xs : Path z) :=
  xs.flatMap (Codec.permutation z.y.x.b).list.put

def endpoints (z : Ground r a) (B : Node z.y.x) (xs : Path z) :=
  Affine.node B ++ names z xs

def input (z : Ground r a) (B : Node z.y.x) (xs : Path z) (packet : Bits) :=
  if xs = [] then false :: false :: packet
  else false :: true :: pair (endpoints z B xs) packet

structure RowPacket (z : Ground r a) where
  n : ℕ
  τ : RightAction z.H (Fin n)
  c : Cells z.H n
  small : SmallCells z.s c

namespace RowPacket

variable {z : Ground r a} (b : RowPacket z)

abbrev board : Board r a := ⟨z,b.n,b.τ,b.c,b.small⟩
abbrev packet := b.board.packet.encode
abbrev entry (B : Node z.y.x) (xs : Path z) := start (input z B xs b.packet)

end RowPacket

structure Round (z : Ground r a) where
  p : RowPacket z
  B : Node z.y.x
  U : Node z.y.x
  chief : ChiefStep B.group U.group
  below : U.group ≤ z.y.z.base.group
  xs : Path z

namespace Round

variable {z : Ground r a} (u : Round z)

abbrev x : Stage r a := ⟨u.p.board,u.B,u.U,u.chief,u.below⟩
abbrev child (b : u.x.Parent) (g : z.H) (j : u.x.Index) : RowPacket z :=
  ⟨_,u.x.act,_,u.x.small_table b g j⟩
abbrev parent (D : z.At u.U) : RowPacket z :=
  ⟨_,u.x.layer.action,_,u.x.parent_small D⟩

abbrev path := Affine.visible u.U :: u.xs
abbrev head := endpoints z u.B u.path
abbrev rest := endpoints z u.U u.xs
abbrev packet := pair u.head u.p.packet
abbrev slotHeader := true :: pair u.packet []
abbrev sent := queue u.packet u.slotHeader []

theorem split : u.head = Affine.node u.B ++ u.rest := by
  unfold head rest endpoints path names
  rw [List.flatMap_cons]
  rfl

theorem begin_eq : u.p.entry u.B u.path = start (false :: true :: u.packet) := by
  rw [RowPacket.entry,input,ite_eq_right (List.cons_ne_nil _ _)]

end Round


end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

