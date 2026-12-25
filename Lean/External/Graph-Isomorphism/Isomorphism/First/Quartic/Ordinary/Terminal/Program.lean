module

public import Isomorphism.First.Quartic.Ordinary.Terminal.Reply
public import Isomorphism.First.Quartic.Ordinary.Pairs.Packet

@[expose] public section

/-!
# Terminal replay for the ordinary linear chain

The terminal slice and the ordinary input suffice to replay the
listed, quick and bounded-search branches. The formula returns the
exact optional answer on the original numbered points.
-/

namespace GI.Quartic.Large.Linear.Engine.Terminal

open GI.Faithful GI.RAM GI.RAM.Formula

variable {α : Type} {Γ : Context α} {x : α → Sample} {B : ∀ i, (x i).Slice}

theorem run (hx : Given Γ x) (hb : At Γ x B)
    (h : ∀ i, (x i).j.cover.denominator ≤ (B i).group) :
    Word Γ (fun i => (x i).terminal
      (((x i).t.segment (B i) (h i)).tryTerminal ((x i).t.measure^26))) :=
  toBase hx (fun i => ((x i).t.segment (B i) (h i)).tryTerminal ((x i).t.measure^26))
    (segment hx hb h hx.single)

theorem quotient (hx : Given Γ x)
    (last : At Γ x (fun i => ((x i).t.chain (x i).t.measure).last)) :
    Word Γ (fun i => (x i).terminal
      (((x i).t.quotientTask (x i).t.measure).tryTerminal ((x i).t.measure^26))) :=
  run hx last (fun i => ((x i).t.chain (x i).t.measure).ascending)

theorem deferred (hx : Given Γ x)
    (last : At Γ x (fun i => ((x i).t.chain (x i).t.measure).last)) :
    Num Γ (fun i => First.Image.bit
      (((x i).t.quotientTask (x i).t.measure).tryTerminal ((x i).t.measure^26) = none)) :=
  failure (x := x) (z := fun i =>
    ((x i).t.quotientTask (x i).t.measure).tryTerminal ((x i).t.measure^26)) (quotient hx last)

end GI.Quartic.Large.Linear.Engine.Terminal
