module

public import Isomorphism.LogSquared.LocalRAM.RankReceipt
public import Isomorphism.First.Quartic.Ordinary.RowMeet.Merge

@[expose] public section

/-! # Constructing the surviving child packet and restoring its answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular
open GI.Height GI.Height.Alignment
open GI.RAM.ShortRead
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Linked.Presented.Side

namespace Rank

namespace Run

variable {r : ℕ} (x : Run r) (l : x.Ready) (z : GeneratorCoset l.packet.C.group)

abbrev ticket := (x.cuts l).request z l.second
abbrev visit := (x.cuts l).frame z l.second
abbrev child : StageInput :=
  ⟨x.y.d,x.y.hd,x.ticket l z,x.visit l z,(x.cuts l).frame_exact z l.second,x.y.j.measure⟩
abbrev question := (visibleUpper x.y.j.measure (x.visit l z)).input
abbrev merged (y : (x.ticket l z).Reply) :=
  (x.cuts l).merged z l.second l.packet.C.host y

abbrev restore (a : Answer l.packet.C.group) :=
  x.A.restorePair x.B l.packet.value x.u l.packet.inside a

end Run

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {x : α → Run r}
    (l : ∀ i, (x i).Ready)
    (hw : Word Γ (fun i => (x i).wire.ready (l i)))
include hw
variable (h : Row.LongBasis Γ (fun i => (x i).row))
include h
variable (z : ∀ i, GeneratorCoset (l i).packet.C.group)
    (hz : Word Γ (fun i => QuarticJoined.present (l i).packet.C.host (z i)))
variable (ports : Ports Γ x)
include hz ports

theorem question :
    Word Γ (fun i => (x i).question (l i) (z i)) :=
  (commonCuts (x := x) l hw h ports).input z hz (fun i => (l i).second)
    (parts (x := x) l hw).2.2 ports.visible.screen.data.measure

theorem merged (y : ∀ i, ((x i).ticket (l i) (z i)).Reply)
    (hy : Word Γ (fun i => ((x i).ticket (l i) (z i)).encodeReply (y i))) :
    Word Γ (fun i => QuarticJoined.reply (l i).packet.C.host ((x i).merged (l i) (z i) (y i))) := by
  have a := commonCuts (x := x) l hw h ports
  have b := a.reduced z hz (fun i => (l i).second) (parts (x := x) l hw).2.2 y hy
  have hs := width (x := fun i => (x i).toVisit) h
  exact Rows.Paired.pull (fun i => (l i).packet.C.host)
    (fun i => (l i).packet.C.presented.permutation)
    (fun i => (l i).packet.C.presented.permutation_injective)
    (fun i => (l i).packet.C.presented.P.lift) z
    (fun i => ((x i).cuts (l i)).reduced (z i) (l i).second (y i))
    hs hs hz (a.image z hz) b

omit hz ports in
theorem restore (a : ∀ i, Answer (l i).packet.C.group)
    (ha : Word Γ (fun i => QuarticJoined.reply (l i).packet.C.host (a i))) :
    Word Γ (fun i => QuarticJoined.reply (x i).target ((x i).restore (l i) (a i))) := by
  let p := fun i => (l i).packet
  have hp := (parts (x := x) l hw).1
  have t := targetColumn (x := fun i => (x i).toVisit) h p hp
  have g := (packetData (x := fun i => (x i).toVisit) h p hp).2
  let f := fun i => (x i).π (p i)
  let r := fun i => (p i).value.rep
  have shift := Solvable.shift (fun i => (x i).target.action) f r a t.size g (t.change a ha)
  have w := Rows.Paired.shorten (fun i => (x i).target)
    (fun i => (a i).map (translateAlong (f i) (r i))) t.size shift
  apply w.congr
  intro i
  dsimp only [Run.restore,Presented.Side.restorePair,Matching.Problem.translate]
  rw [Option.map_map]
  rfl



end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
