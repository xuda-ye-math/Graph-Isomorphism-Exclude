module

public import Isomorphism.LogSquared.FrameRAM.LocalModelChoice

@[expose] public section

/-! # Installing the scanned models without changing the high subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Wide.Wire GI.Service DualAxis

namespace Space
variable (q : Space) {p r : ℕ} (k : Detect.Recognized q.G p r)

def chosen : High q.G p r :=
  { k.val with
    width := fun j => (q.choice k j).width
    model := fun j => (q.choice k j).model }

theorem chosen_positions : q.positions (q.chosen k) = q.positions k.val := rfl

theorem chosen_lift (i : k.val.I) :
    Detect.cover (q.chosen k) i = Detect.cover k.val i := rfl

end Space

def Selected (Γ : Formula.Context α) (u : α → Choice) :=
  MatchPlay.Ready Γ (fun i => (u i).deck)

theorem Paired.selected {a : α → Space} {f : ∀ i, (a i).DualList} {p r : α → ℕ}
    {k : ∀ i, Detect.Recognized (a i).G (p i) (r i)}
    {j : ∀ i, (k i).val.I}
    (d : Paired Γ f) (hr : Num Γ r) (hj : Num Γ (fun i =>
      Roster.rank ((a i).positions (k i).val).after (j i))) :
    Selected Γ (fun i => (a i).choice (k i) (j i)) :=
  d.simpleDeck (k := fun i => (k i).val) hr hj
end Local

end Node

end GI.LogSquared.FrameRAM
end
