module

public import Isomorphism.First.Quartic.Ordinary.RowSlice.Tests
public import GIMachine.Quartic.Aligned.Joined.Runtime
public import GIMachine.First.Restrict.Assemble

@[expose] public section

/-!
# A fixed header for every rank test

The dimensions and owner vector come from the visible ordinary row.
The packet contains its own copy of this header so that the normalized
product and the two local answers have canonical decoding boundaries.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment
open GI.RAM.Quartic.Aligned.Common

namespace Case

variable {r : Tables.Rates} (x : Case r)

abbrev layout := QuarticJoined.Layout.ofSides x.A x.B
abbrev header := x.layout.header []
abbrev wire := QuarticJoined.data x.header x.A x.B x.u
abbrev Progress := Sum (Option x.Ready) x.Packet

end Case

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Case r}
    (h : Rows.Measured Γ (fun i => (x i).row))
include h

theorem header_word : Word Γ (fun i => (x i).header) := by
  have k := h.panel heightOperations
  let n := fun i => (x i).layout.n
  have ho := (k.liftFin n).owner Sigma.snd (Num.finIndex Γ n)
  have hw := Restrict.vector_word (c := fun _ => Codec.nat)
    (f := fun i => (x i).layout.owner) k.marks ho.put
  exact (Fields.frame_word k.topDegree.put).append ((Fields.frame_word k.marks.put).append
    ((Fields.frame_word k.rows.put).append ((Fields.frame_word hw).append (Word.const Γ []))))

theorem layout :
    QuarticJoined.Layout.Display Γ (fun i => (x i).layout) (fun _ => []) :=
  QuarticJoined.Layout.display (header_word (x := x) h)

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

