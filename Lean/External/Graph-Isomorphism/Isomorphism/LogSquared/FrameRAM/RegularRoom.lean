module

public import Isomorphism.LogSquared.FrameRAM.LabelService

@[expose] public section

/-! # Intersection in every subgroup of the deletion-stable passive host -/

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
namespace Numbered
variable (b : Node) (d : RegularOrder b.v.P.T b.Y)

abbrev tailGroup := (perm b.v.q.incl).toPerm.range
abbrev host := (⊤ : Subgroup (∀ j, b.v.P.T j)).prod (tailGroup b)

theorem contains (g : b.H) : b.v.q.incl g ∈ host b := by
  refine ⟨Subgroup.mem_top _,g,?_⟩
  rw [perm,RightAction.toPerm_ofPerm]
  rfl

variable (sol : Group.IsSolvable b.passiveImage)
include sol in
theorem inside {S : Type} [Group S] (u : S →* Full b.v.P.T b.Y)
    (hs : ∀ x, u x ∈ host b) : Group.IsSolvable (ListedPair.back d u).range :=
  let _ : Group.IsSolvable (tailGroup b) := sol
  ListedPair.solvable d u (tailGroup b) (fun x => (hs x).2)

def room (sol : Group.IsSolvable b.passiveImage) : Model.Room (model b d) where
  host := host b
  contains := contains b
  closed _ _ h := ⟨Subgroup.mem_top _,h.2⟩
  solve u hu hs := ListedPair.response d u hu (inside b d sol u hs)

variable (p : α → Node) {m : ∀ i, RegularOrder (p i).v.P.T (p i).Y}

theorem readyRoom (ok : ∀ i, Group.IsSolvable (p i).passiveImage) (h : RegularOrder.Read Γ m) :
    Model.Ready Γ (a := targets p m) (p := fun i => model (p i) (m i))
      (fun i => room (p i) (m i) (ok i)) := by
  intro β Δ e inc J _ u hu sub
  exact ListedPair.service (h.pull inc) u hu
    (fun i => inside (p (e i)) (m (e i)) (ok (e i)) (u i) (sub i))

end Numbered

end Node

end GI.LogSquared.FrameRAM
end
