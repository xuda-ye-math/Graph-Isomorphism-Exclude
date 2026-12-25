module

public import Isomorphism.LogSquared.LocalRAM.Stopped

@[expose] public section

/-!
# A single physical exchange for the terminal child

A zero-mass child can be answered without an enumeration of its
kernel. Read the top reply, recover the pair at the starting slice,
and project immediately to the ordinary coordinates.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Wide.Wire.Exit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Layer
open GI.Quartic.Large.Linear.Engine
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α : Type} {Γ : Context α} {x : α → StageInput}

open GI.Quartic.OrdinaryRAM.Regular.Layers (Script Plays)

def response (u : StageInput) (b : (request u).pureTop.Reply) :=
  let a := u.sample.t.fromTop (path u) ((request u).read b)
  u.j.recoverSingle u.hd (u.sample.t.finishPairs a)

def exchange (u : StageInput) (b : (request u).pureTop.Reply) : Script :=
  [(false :: ShortRead.Second.question u.m (request u).pureTop,(request u).pureTop.wireReply b)]

variable (hx : Given Γ (fun i => (x i).sample) .logSquared)
    (hz : ∀ i, (x i).F.taskMass = 0)
    (b : ∀ i, (request (x i)).pureTop.Reply)
    (good : ∀ i, (request (x i)).pureTop.Good (b i))

include hx hz good

theorem back (hb : Word Γ (fun i => (request (x i)).pureTop.wireReply (b i))) :
    Word Γ (fun i => (x i).j.encodeReply (response (x i) (b i))) := by
  let a := fun i => (path (x i)).ascending
  let y := fun i => (request (x i)).read (b i)
  have last := endpoint hx hz
  have read := Pairs.readTop hx last a b hb good
  have ready := Pairs.recover_word hx last a y read
  apply (Pairs.finish hx _ ready).congr
  intro i
  exact congrArg (fun z => (x i).j.encodeReply
    ((x i).j.recoverSingle (x i).hd ((x i).sample.t.finishPairs z)))
    (no_move (x i) (hz i) ((x i).sample.t.recoverAt _ (a i) (y i))).symm

theorem terminal (hm : Num Γ (fun i => (x i).m)) :
    Plays Γ (fun i => exchange (x i) (b i))
      (fun i => (x i).j.encodeReply (response (x i) (b i))) := by
  have call := GI.Quartic.OrdinaryRAM.Regular.Layers.Plays.ask
    ((Word.bit Γ false).append (question hx hz hm))
    (fun i => (request (x i)).pureTop.wireReply (b i))
  refine GI.Quartic.OrdinaryRAM.Regular.Layers.Plays.finish call ?_
  intro β k hw
  exact back (hx.reindex k) (fun i => hz (k i)) (fun i => b (k i)) (fun i => good (k i)) hw

end GI.LogSquared.Wide.Wire.Exit
end
