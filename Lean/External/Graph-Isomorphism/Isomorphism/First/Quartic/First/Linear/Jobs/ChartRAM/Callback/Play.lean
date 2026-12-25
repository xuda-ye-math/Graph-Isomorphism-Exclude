module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Callback.Stop

@[expose] public section

/-!
# One terminal question or one ordinary child

The callback consumes exactly one reply. A terminal question uses
the pure top of the stopping slice, followed by the ordinary return
walk. Otherwise the child receives the original visible packet and
its reply is passed through unchanged.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful

open GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open GI.RAM.Quartic.Aligned.Common

namespace Callback

abbrev question (a : Gate.Input) := (a.F.question a.x.hd).pureTop

def Describes (a : Gate.Input) (l : Script) (out : Bits) : Prop :=
  (a.F.Reached a.x.hd → ∃ z : (question a).Reply, (question a).Good z ∧
    l = [(false :: ShortRead.Second.question a.size (question a),(question a).wireReply z)] ∧
    out = a.x.j.encodeReply (a.F.process a.x.hd 0 z).1) ∧
  (¬a.F.Reached a.x.hd → l = [(true :: false :: a.word,out)])

variable {α β : Type} {Γ : Context α} {x : α → Gate.Input}
namespace Known

variable (h : Known Γ x)
include h

theorem terminal (W : Traversal) (z : ∀ i, (Callback.question (x i)).Reply)
    (good : ∀ i, (Callback.question (x i)).Good (z i)) :
    Plays Γ (fun i => [(false :: ShortRead.Second.question (x i).size (Callback.question (x i)),
      (Callback.question (x i)).wireReply (z i))])
      (fun i => (x i).x.j.encodeReply ((x i).F.process (x i).x.hd 0 (z i)).1) := by
  apply Plays.finish (Plays.ask (h.question W)
    (fun i => (Callback.question (x i)).wireReply (z i)))
  intro β e hw
  exact Gate.finish W (h.reindex e).engine (h.reindex e).target 0
    (fun i => z (e i)) hw (fun i => good (e i))

theorem run (W : Traversal) {l : α → Script} {out : α → Bits}
    (desc : ∀ i, Describes (x i) (l i) (out i)) :
    Plays Γ l out := by
  apply Plays.cases (h.reached W)
  · let e := @Subtype.val α (fun i => (x i).F.Reached (x i).x.hd)
    choose z good hs hw using fun i : {i // (x i).F.Reached (x i).x.hd} =>
      (desc i.val).1 i.property
    exact ((h.reindex e).terminal W z good).congr (fun i => (hs i).symm)
      (fun i => (hw i).symm)
  let e := @Subtype.val α (fun i => ¬(x i).F.Reached (x i).x.hd)
  have ask := (Word.bit (Γ.reindex e) true).append
    ((Word.bit _ false).append (h.packet.reindex e))
  exact (Plays.ask ask (fun i => out (e i))).congr
    (fun i => ((desc (e i)).2 i.property).symm) (fun _ => rfl)

end Known
end Callback
end GI.Quartic.Large.Linear.Jobs.ChartRAM


