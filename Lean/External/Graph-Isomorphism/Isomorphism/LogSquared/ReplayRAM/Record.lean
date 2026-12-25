module

public import Isomorphism.LogSquared.ReplayRAM.Turn
public import GIReduce.Bound.LogSquared.Dispatch

@[expose] public section

/-! # A transcript indexed by reached occurrences in a faithful query -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.Quartic.OrdinaryRAM.Regular.Layers (Script)
variable {d : ℕ} {j : Faithful.Input d}

def wire (d : ℕ) : Wire (fun j : Faithful.Input d => j.Reply) where
  request y := header d y.payload.encode
  response y a := y.encodeReply a

abbrev Plan (j : Faithful.Input d) := Query (fun y : Child j => y.val.Reply) j.Reply

def pairAt (f : Children j) (y : Child j) : Bits × Bits :=
  (y.val.payload.encode,y.val.encodeReply (f y))

def tapeOf (p : Plan j) (f : Children j) : Script :=
  (p.requests f).map (pairAt f)

def record (p : Plan j) (f : Children j) : Deck where
  d := d
  body := j.payload.encode
  log := tapeOf p f
  answer := j.encodeReply (p.run f)

theorem tape_ask {y : Child j} {c : y.val.Reply → Plan j} {f : Children j} :
    tapeOf (j := j) (.ask y c) f = pairAt f y :: tapeOf (c (f y)) f := rfl

theorem tape_length (p : Plan j) (f : Children j) :
    (tapeOf p f).length = (p.requests f).length := List.length_map _

end GI.LogSquared.Replay
end
