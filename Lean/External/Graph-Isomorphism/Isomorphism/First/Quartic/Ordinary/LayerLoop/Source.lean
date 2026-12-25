module

public import GIMachine.Graph.Rooted.Formula.Basic
public import Isomorphism.First.Quartic.Ordinary.Residual.Trace

@[expose] public section

/-!
# A source for replaying the structural layers

A single turn has access to the input, the degree, the scale and the
answers received so far. The remaining transcript appears only in
the correctness statement, where it specifies the next event.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula

structure Source where
  d : ℕ
  hd : 5 ≤ d
  v : Bits
  answer : Bits
  log : List (Bits × Bits)

def Source.Next (ok : Source → Prop) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {x : α → Source}
    (pre rem : α → List (Bits × Bits)),
    (∀ i, ok (x i)) → (∀ i, pre i ++ rem i = (x i).log) →
    Num Γ (fun i => (x i).d) → Num Γ (fun i => (Scales.mk (x i).d).W) →
    Word Γ (fun i => (x i).v) → Word Γ (fun i => tape (pre i)) →
    Word Γ (fun i => event (x i).answer (rem i))

end GI.Quartic.OrdinaryRAM.Regular.Layers
