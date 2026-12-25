module

public import GIMachine.Quartic.Solvable.Inspect.Cases
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Decision

@[expose] public section

/-!
# Public inputs and outputs of commuting-algebra inspection

A failed dispatch contributes a single false bit, leaving the field
continuation to the stage runner. Completed decisions use their public
tags. The abelian branch has only a base case and a proper cut.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image

namespace Frame

def inspectBits (F : Frame) : Option F.N.Decision → Bits
  | none => [false]
  | some d => true :: F.decision d

end Frame

namespace Inspect

def Available : Prop :=
  ∀ {α : Type} {Γ : Context α} {F : α → Frame}, Data Γ F →
    ∀ (hn : ∀ a, 0 < (F a).N.dimension) (s : ∀ a, List (F a).N.G)
      [∀ a, (listGroup (s a)).Normal]
      (ha : ∀ a, (F a).N.action.Commuting (listGroup (s a))),
      PermList Γ (fun a => (s a).map (F a).act) →
      Word Γ (fun a => (F a).inspectBits ((F a).inspect (hn a) (s a) (ha a)))

def Abelian : Prop :=
  ∀ {α : Type} {Γ : Context α} {F : α → Frame}, Data Γ F →
    ∀ (hn : ∀ a, 0 < (F a).N.dimension) (ha : ∀ a, (F a).N.Abelian),
      Word Γ (fun a => (F a).simple ((F a).N.abelianChoice (hn a) (ha a)))

end Inspect

end GI.RAM.First.Quartic.Inflation.Solvable
