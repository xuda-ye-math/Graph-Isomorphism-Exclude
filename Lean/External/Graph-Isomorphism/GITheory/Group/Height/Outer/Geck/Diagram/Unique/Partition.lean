module

public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitData

@[expose] public section

/-!
# A partition of the positive roots

An ordered collection giving any chosen part of the positive roots
first is sufficient to refine the left factor of a Bruhat cell.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [Fintype ι] [P.IsReduced]

def PositivePartition (b : P.Base) (K : Type*) [Field K] : Prop :=
  ∀ (S : ι → Prop) (u : Rep b K), u ∈ (splitDatum b K).U →
    ∃ x ∈ (⨆ i, ⨆ _ : b.IsPos i ∧ S i, (frame b K i).root),
    ∃ y ∈ (⨆ i, ⨆ _ : b.IsPos i ∧ ¬ S i, (frame b K i).root), u = x * y

end GI.Geck.Bruhat
