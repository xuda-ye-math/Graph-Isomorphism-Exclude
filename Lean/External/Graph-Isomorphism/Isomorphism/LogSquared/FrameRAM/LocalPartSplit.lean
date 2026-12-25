module

public import Isomorphism.LogSquared.FrameRAM.LocalPartMoving

@[expose] public section

/-! # Explicit presentations of the quiet and loud restrictions -/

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
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open Submodule

namespace Space
variable (b : Space) (E : Subgroup b.G)

abbrev fixedSpace := DualAxis.stationary (b.act.comp E.subtype)
abbrev movedSpace := DualAxis.moving (b.act.comp E.subtype)
abbrev Splits := IsCompl (b.fixedSpace E) (b.movedSpace E)

def fixedAction [E.Normal] :=
  b.subspace (fixed_normal _ _ (normalizes b.act E))
def movedAction [E.Normal] :=
  b.subspace (moving_normal _ _ (normalizes b.act E))
def activeAction :=
  (b.cut E).subspace (moving_stable (b.act.comp E.subtype))

end Space

namespace Member
variable (m : Member Γ S) (d : Paired Γ f) (e : ∀ i, (a i).Splits (S i))
include m d

theorem stationary : Known Γ (a := a) (fun i => (a i).fixedSpace (S i)) :=
  ⟨fun inc => (m.cut d).toRead.stationary.mem inc⟩

theorem moving : Known Γ (a := a) (fun i => (a i).movedSpace (S i)) :=
  ⟨fun inc => (m.cut d).moving.mem inc⟩

include e

variable [∀ i, (S i).Normal]

theorem quiet :
    Paired Γ (a := fun i => (a i).fixedAction (S i))
      (fun i => (a i).partForms (f i) (e i)) :=
  (m.stationary d).restrict (m.moving d) d (fun i => fixed_normal _ _ (normalizes (a i).act (S i))) e

theorem loud :
    Paired Γ (a := fun i => (a i).movedAction (S i))
      (fun i => (a i).partForms (f i) (e i).symm) :=
  (m.moving d).restrict (m.stationary d) d (fun i => moving_normal _ _ (normalizes (a i).act (S i)))
    (fun i => (e i).symm)

omit [∀ i, (S i).Normal] in
theorem active :
    Paired Γ (a := fun i => (a i).activeAction (S i))
      (fun i => (a i).partForms (f i) (e i).symm) :=
  (m.cut d).moving.restrict (m.cut d).toRead.stationary (m.cut d)
    (fun i => moving_stable ((a i).act.comp (S i).subtype)) (fun i => (e i).symm)

end Member
end Local

end Node

end GI.LogSquared.FrameRAM
end
