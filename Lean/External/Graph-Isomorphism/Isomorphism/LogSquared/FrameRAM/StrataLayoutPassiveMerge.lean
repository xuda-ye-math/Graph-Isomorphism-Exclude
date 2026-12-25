module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutPassive

@[expose] public section

/-! # Appending the newly stationary factors and their addresses -/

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
namespace PassiveList
variable {p r : ℕ} {O I : Type} {B : O → PassiveFactor p r} {C : I → PassiveFactor p r}

variable (x : PassiveList B) (y : PassiveList C)

def merge : PassiveList (Sum.elim B C) where
  sites := x.merged y
  labels := fun i => match i with
    | ⟨.inl j,h⟩ => x.labels ⟨j,h⟩
    | ⟨.inr j,h⟩ => y.labels ⟨j,h⟩
  vectors := fun i => match i with
    | ⟨.inl j,h⟩ => x.vectors ⟨j,h⟩
    | ⟨.inr j,h⟩ => y.vectors ⟨j,h⟩
  forms := fun i => match i with
    | ⟨.inl j,h⟩ => x.forms ⟨j,h⟩
    | ⟨.inr j,h⟩ => y.forms ⟨j,h⟩

theorem pool_merge : (x.merge y).pool = x.pool ++ y.pool := by
  change (x.sites.rows.map (west C) ++ y.sites.rows.map (east B)).map _ = _
  rw [List.map_append,List.map_map,List.map_map]
  rfl

theorem codes_merge (g : ∀ i, (Sum.elim B C i).G) :
    (x.merge y).codes g =
      x.codes (fun i => g (.inl i)) ++ y.codes (fun i => g (.inr i)) := by
  unfold codes
  change (x.sites.rows.map (west C) ++ y.sites.rows.map (east B)).map _ = _
  rw [List.map_append,List.map_map,List.map_map]
  rfl

def rear [Fintype O] {P Z : Type} [Group P] (D : PassiveData P Z B)
    (s : Unique Z) : Rear p r where
  O := O
  B := B
  P := P
  Z := Z
  single := s
  D := D
  sites := x.sites
  labels := x.labels
  vectors := x.vectors
  forms := x.forms

end PassiveList
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
