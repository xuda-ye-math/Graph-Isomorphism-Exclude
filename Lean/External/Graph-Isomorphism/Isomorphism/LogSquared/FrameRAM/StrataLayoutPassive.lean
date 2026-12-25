module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutTransport
public import Isomorphism.LogSquared.FrameRAM.LocalGridAppend

@[expose] public section

/-! # Numbered supported factors independent of their joint image -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout

structure PassiveList {p r : ℕ} {O : Type} (B : O → PassiveFactor p r) where
  sites : CoverTable (Supported B)
  labels : ∀ i : Supported B, CoverTable (B i.val).G
  vectors : ∀ i : Supported B, CoverTable (B i.val).V
  forms : ∀ i : Supported B, CoverTable (Module.Dual (B i.val).F (B i.val).V)

namespace PassiveList
variable {p r : ℕ} {O I : Type} {B : O → PassiveFactor p r} {C : I → PassiveFactor p r}

variable (x : PassiveList B) (y : PassiveList C)

abbrev atSite (i : Supported B) : Local.Tables where
  space := { G := (B i.val).G
             F := (B i.val).F
             V := (B i.val).V
             act := (B i.val).ρ
             labels := x.labels i
             vectors := x.vectors i }
  forms := x.forms i

abbrev pool := x.sites.rows.map x.atSite
def codes (g : ∀ i, (B i).G) :=
  x.sites.rows.map fun i => Roster.rank (x.labels i) (g i.val)

def west (C : I → PassiveFactor p r) (i : Supported B) :
    Supported (Sum.elim B C) := ⟨Sum.inl i.val,i.property⟩
def east (B : O → PassiveFactor p r) (i : Supported C) :
    Supported (Sum.elim B C) := ⟨Sum.inr i.val,i.property⟩

def merged : CoverTable (Supported (Sum.elim B C)) where
  rows := x.sites.rows.map (west C) ++ y.sites.rows.map (east B)
  all := by
    rintro ⟨i|j,h⟩
    · exact List.mem_append_left _ (List.mem_map.mpr
        ⟨⟨i,h⟩,x.sites.all _,rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨⟨j,h⟩,y.sites.all _,rfl⟩)
  unique := by
    refine List.nodup_append.mpr ⟨x.sites.unique.map ?_,y.sites.unique.map ?_,?_⟩
    · exact fun _ _ h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
    · exact fun _ _ h => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
    intro i hi j hj e
    subst j
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,_,e⟩ := List.mem_map.mp hj
    cases e

end PassiveList
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
