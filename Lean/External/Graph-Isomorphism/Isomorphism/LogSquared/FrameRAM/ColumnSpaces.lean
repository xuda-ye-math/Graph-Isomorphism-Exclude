module

public import Isomorphism.LogSquared.FrameRAM.ColumnPositive
public import Isomorphism.LogSquared.FrameRAM.PlaneGenerate

@[expose] public section

/-! # The concrete column subspace is spanned without enumerating the coefficient ring -/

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
namespace Column
variable (v : Node) (i : Fin v.B.m)

open Plane
attribute [local instance] Node.restrict Node.tower

abbrev lines := (Coordinates.fromBasis v.B.space).gens
abbrev generators := (lines v).map (project v i)

theorem generates : rowSpan v.F (generators v i) = ambient v i := by
  rw [generators,row_span_map,lines,Coordinates.spans,Submodule.map_top]

theorem columnSpan (x : v.V) :
    rowSpan v.F ((v.orbit x).map (project v i)) = cut v i x := row_span_map _ _

def host : (source v).Flat :=
  (source v).generate (ambient v i) (generators v i) (generates v i)

def label (x : v.V) : (source v).Flat :=
  (source v).generate (cut v i x) ((v.orbit x).map (project v i)) (columnSpan v i x)

abbrev chart := (host v i).inside
abbrev endpoint (x : v.V) := (host v i).restrict (label v i x)

theorem endpoint_eq (x : v.V) : (endpoint v i x).U = space v i x := rfl
end Column

end Node

end GI.LogSquared.FrameRAM
end
