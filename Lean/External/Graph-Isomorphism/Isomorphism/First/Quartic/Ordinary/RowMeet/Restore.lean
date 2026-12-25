module

public import Isomorphism.First.Quartic.Ordinary.RowMeet.Merge

@[expose] public section

/-!
# Input and answer of the visit to the common frame

The second coset is the one stored at the fixed point. The first
one is the answer of the subsequent comparison on the common host.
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
open GI.RAM.ShortRead

namespace Case

variable {r : Tables.Rates} (x : Case r) (l : x.Ready) (z : GeneratorCoset l.packet.C.group)

abbrev ticket := (x.cuts l).request z l.second
abbrev visit := (x.cuts l).frame z l.second
abbrev question := (visibleUpper x.measure (x.visit l z)).input
abbrev merged (y : (x.ticket l z).Reply) :=
  (x.cuts l).merged z l.second l.packet.C.host y

abbrev restore (a : Answer l.packet.C.group) :=
  x.A.restorePair x.B l.packet.value x.u l.packet.inside a

end Case

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Case r}
    (l : ∀ i, (x i).Ready)
    (hw : Word Γ (fun i => (x i).wire.ready (l i)))
include hw
variable (h : Rows.Measured Γ (fun i => (x i).row))
include h
variable (z : ∀ i, GeneratorCoset (l i).packet.C.group)
    (hz : Word Γ (fun i => QuarticJoined.present (l i).packet.C.host (z i)))
include hz

theorem question :
    Word Γ (fun i => (x i).question (l i) (z i)) :=
  (commonCuts (x := x) l hw h).input z hz (fun i => (l i).second)
    (parts (x := x) l hw).2.2 h.data.measure

theorem merged (y : ∀ i, ((x i).ticket (l i) (z i)).Reply)
    (hy : Word Γ (fun i => ((x i).ticket (l i) (z i)).encodeReply (y i))) :
    Word Γ (fun i => QuarticJoined.reply (l i).packet.C.host ((x i).merged (l i) (z i) (y i))) := by
  have a := commonCuts (x := x) l hw h
  have b := a.reduced z hz (fun i => (l i).second) (parts (x := x) l hw).2.2 y hy
  have hs := width (x := x) h
  exact Rows.Paired.pull (fun i => (l i).packet.C.host)
    (fun i => (l i).packet.C.presented.permutation)
    (fun i => (l i).packet.C.presented.permutation_injective)
    (fun i => (l i).packet.C.presented.P.lift) z
    (fun i => ((x i).cuts (l i)).reduced (z i) (l i).second (y i))
    hs hs hz (a.image z hz) b

omit hz in
theorem restore (a : ∀ i, Answer (l i).packet.C.group)
    (ha : Word Γ (fun i => QuarticJoined.reply (l i).packet.C.host (a i))) :
    Word Γ (fun i => QuarticJoined.reply (x i).target ((x i).restore (l i) (a i))) := by
  let p := fun i => (l i).packet
  have hp := (parts (x := x) l hw).1
  have t := targetColumn (x := x) h p hp
  have g := (packetData (x := x) h p hp).2
  let f := fun i => (x i).π (p i)
  let r := fun i => (p i).value.rep
  have shift := Solvable.shift (fun i => (x i).target.action) f r a t.size g (t.change a ha)
  have w := Rows.Paired.shorten (fun i => (x i).target)
    (fun i => (a i).map (translateAlong (f i) (r i))) t.size shift
  apply w.congr
  intro i
  dsimp only [Case.restore,Presented.Side.restorePair,Matching.Problem.translate]
  rw [Option.map_map]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

