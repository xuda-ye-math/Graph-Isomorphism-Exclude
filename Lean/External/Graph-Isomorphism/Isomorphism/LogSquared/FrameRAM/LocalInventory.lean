module

public import Isomorphism.LogSquared.FrameRAM.LocalDual
public import Isomorphism.LogSquared.FrameRAM.PassiveLayout

@[expose] public section

/-! # Jointly numbered active and passive actions at one frame -/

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

structure Tables where
  space : Space
  forms : space.DualList

abbrev Seen (Γ : Formula.Context α) (p : α → Tables) :=
  Paired Γ (a := fun i => (p i).space) (fun i => (p i).forms)

/-- Both lists refer to the displayed representations. The local groups
can change, but every label denotes an actual element of its current group. -/
structure Inventory (s : Profile) (r W u : ℕ) where
  recd : s.Record r W u
  single : Unique recd.Z
  labels : ∀ i, CoverTable (s.P.T i)
  vectors : ∀ i, CoverTable (recd.atlas.slots i).V
  forms : ∀ i, CoverTable (Dual (recd.atlas.slots i).F (recd.atlas.slots i).V)
  sites : CoverTable (Supported recd.B)
  old : ∀ i : Supported recd.B, CoverTable (recd.B i.val).G
  points : ∀ i : Supported recd.B, CoverTable (recd.B i.val).V
  tests : ∀ i : Supported recd.B, CoverTable (Dual (recd.B i.val).F (recd.B i.val).V)

namespace Inventory
variable {s : Profile} {r W u : ℕ} (a : Inventory s r W u)

def front (j : s.P.I) : Tables where
  space := { G := s.P.T j
             F := (a.recd.atlas.slots j).F
             V := (a.recd.atlas.slots j).V
             act := (a.recd.atlas.slots j).matrix
             labels := a.labels j
             vectors := a.vectors j }
  forms := a.forms j

def back (j : Supported a.recd.B) : Tables where
  space := { G := (a.recd.B j.val).G
             F := (a.recd.B j.val).F
             V := (a.recd.B j.val).V
             act := (a.recd.B j.val).ρ
             labels := a.old j
             vectors := a.points j }
  forms := a.tests j

abbrev pool := a.sites.rows.map a.back
abbrev code (g : s.passive) := a.sites.rows.map fun j =>
  Roster.rank (a.old j) (a.recd.action.factor j.val g)
abbrev bitCost := 66 * ∑ i, passiveWidth (a.recd.B i)

variable {J : Subgroup (Equiv.Perm s.Y)} (h : J ≤ s.passive)

def thin : Inventory (s.thin J) r W u :=
  ⟨a.recd.thin h,a.single,a.labels,a.vectors,a.forms,a.sites,a.old,a.points,a.tests⟩

def erase (B : Finset s.P.I) : Inventory (s.erase B J) r W u :=
  ⟨a.recd.erase B h,a.single,fun i => a.labels i.val,fun i => a.vectors i.val,
    fun i => a.forms i.val,a.sites,a.old,a.points,a.tests⟩

end Inventory
end Local

end Node

end GI.LogSquared.FrameRAM
end
