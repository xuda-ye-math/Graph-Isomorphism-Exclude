module

public import Isomorphism.LogSquared.StairRAM.Decision

@[expose] public section

/-!
# Returning through exactly the layers reached in the forward scan

A good top reply determines the initial pair profile at the endpoint.
The reverse walk uses the very same cap and target, including in
the case of an empty answer.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Scan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Layer
open GI.Quartic.Large.Linear.Engine

variable {α : Type} {Γ : Context α} {x : α → Sample}
    (h : Given Γ x .logSquared)

abbrev request (z : Sample) := Stair.question (whole z.j) z.hd

def output (z : Sample) (b : (request z).pureTop.Reply) :=
  let a := z.t.fromTop (path z) ((request z).read b)
  z.j.encodeReply (z.j.recoverSingle z.hd (z.t.finishPairs a))

include h

theorem back (b : ∀ i, (request (x i)).pureTop.Reply)
    (hb : Word Γ (fun i => (request (x i)).pureTop.wireReply (b i)))
    (good : ∀ i, (request (x i)).pureTop.Good (b i)) :
    Word Γ (fun i => output (x i) (b i)) := by
  let a := fun i => (path (x i)).ascending
  let y := fun i => (request (x i)).read (b i)
  have hy := fun i => (request (x i)).read_good (b i) (good i)
  have last := endpoint h
  have read := Pairs.readTop h last a b hb good
  have ready := Pairs.recover_word h last a y read
  have bound := Pairs.recover_short x (fun i => (path (x i)).last) a y hy
  have walk := Primitive.carry (traversal First.Quartic.Inflation.Solvable.solver)
    h (goal h) (fun i => path (x i)) (fun i => ⟨(whole (x i).j).full,rfl⟩) _ ready bound
    (fun i => ⟨⟨(x i).t.initial _ (a i) (hy i).1,fun _ => 0,Nat.zero_le _⟩,rfl⟩)
  exact Pairs.finish h _ walk

end GI.LogSquared.Wide.Wire.Scan
end
