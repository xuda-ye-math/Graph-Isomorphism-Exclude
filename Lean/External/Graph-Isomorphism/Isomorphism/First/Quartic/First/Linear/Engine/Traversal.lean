module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic

@[expose] public section

/-!
# Observable results of the two passes

The controller needs a generator list for the final slice. For its
return pass, the initial answer is the data of a verified profile.
The profile itself is proof-side information, never an input word.
-/

namespace GI.Quartic.Large.Linear.Engine

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Layer

structure Traversal : Prop where
  endpoint : ∀ {phase : Phase} {α : Type} {Γ : Context α} {x : α → Sample} {B T : ∀ i, (x i).Slice}
    (p : ∀ i, Stairs ((x i).threshold phase) (T i) (B i)),
    Given Γ x phase → At Γ x B → At Γ x T →
    (∀ i, ∃ h, p i = Stairs.build ((x i).threshold phase) (T i) (B i) h) →
    At Γ x (fun i => (p i).last)
  carry : ∀ {phase : Phase} {α : Type} {Γ : Context α} {x : α → Sample} {B T : ∀ i, (x i).Slice}
    (p : ∀ i, Stairs ((x i).threshold phase) (T i) (B i)),
    Given Γ x phase → At Γ x B → At Γ x T →
    (∀ i, ∃ h, p i = Stairs.build ((x i).threshold phase) (T i) (B i) h) →
    ∀ z : ∀ i, (x i).t.Profile (x i).t.affineRate (p i).last,
    AtPairs Γ x (fun i => (z i).result.data) →
    (∀ i, (x i).short (z i).result.data) →
    AtPairs Γ x (fun i => (x i).t.carry (p i) (z i).result.data)

end GI.Quartic.Large.Linear.Engine
