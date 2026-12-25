module

public import Isomorphism.First.Quartic.Ordinary.Layers.Compose
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Source

@[expose] public section

/-!
# Removing the final result frame

The outer loop needs the unframed response. A request is already in
the desired format. No part of the next reply enters the calculation.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common

private def head : Script → Bits
  | [] => []
  | z :: _ => z.1

private theorem served (pre rem : Script) :
    Served (pre ++ rem) (tape pre) rem.isEmpty (head rem) := by
  cases rem with
  | nil => simpa [head] using Served.supplied pre []
  | cons z l => exact Served.paused pre z.1 z.2 l

private theorem strip (answer : Bits) (l : Script) :
    let w := report answer l.isEmpty (head l)
    (if w.headD false then w else false :: Fields.first (w.drop 1)) = event answer l := by
  cases l with
  | nil =>
    change false :: Fields.first (Driver.frame answer ++ []) = false :: answer
    rw [Fields.first_frame]
  | cons => rfl

theorem Plays.next {α : Type} {Γ : Formula.Context α} {l : α → Script} {u : α → Bits}
    (h : Plays Γ l u) (pre rem : α → Script) (hp : ∀ i, pre i ++ rem i = l i)
    (hw : Word Γ (fun i => tape (pre i))) :
    Word Γ (fun i => event (u i) (rem i)) := by
  have use : ∀ i, Served (l i) (tape (pre i)) (rem i).isEmpty (head (rem i)) :=
    fun i => hp i ▸ served (pre i) (rem i)
  have q : Word Γ (fun i => report (u i) (rem i).isEmpty (head (rem i))) := h id use hw
  exact (q.iteTop q ((Word.bit _ false).append
    (Fields.first_word (q.drop (Num.const _ 1))))).congr (fun i => strip _ _)

end GI.Quartic.OrdinaryRAM.Regular.Layers
