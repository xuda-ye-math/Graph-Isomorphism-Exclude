module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsResidual

@[expose] public section

/-! # Represent the two intersections in their common invariant layer -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Rows
variable {w : Route} {s : Source w} {d : Equation s} (r : Rows d)

variable (u : d.Slice)
def plain : Equation s where
  V := u.U
  n := u.innerBasis.1
  b := u.innerBasis.2
  E := {
    linear := d.ρ.subaction u.U u.stable
    delta := fun _ => 0
    law := fun _ _ => by rw [map_zero,zero_add]
    target := 0 }

def onBand (x : List d.V) : List u.U :=
  (meet u x).pmap (P := fun v => v ∈ u.U) (fun v hv => ⟨v,hv⟩) (fun _ hx =>
    (meet_span u x).le.trans inf_le_right (row_mem hx))

theorem onBand_map (x : List d.V) : (onBand u x).map u.U.subtype = meet u x := by
  erw [onBand,List.map_pmap]
  exact (List.pmap_eq_map (f := id) _).trans (List.map_id _)

theorem onBand_span (x : List d.V) :
    (rowSpan (ZMod w.p) (onBand u x)).map u.U.subtype = rowSpan (ZMod w.p) x ⊓ u.U := by
  rw [← row_span_map,onBand_map,meet_span]

def inner : Rows (plain u) := ⟨onBand u r.xs,onBand u r.ys⟩

theorem inner_eq : (r.inner u).hit = r.low u := by
  ext g
  change (rowSpan (ZMod w.p) (onBand u r.xs)).map
    ((d.ρ.subaction u.U u.stable).act g) = rowSpan (ZMod w.p) (onBand u r.ys) ↔
    d.ρ.subspaces.act (r.X ⊓ u.U) g = r.Y ⊓ u.U
  rw [← (Submodule.map_injective_of_injective u.U.subtype_injective).eq_iff,
    ← Submodule.map_comp,
    show u.U.subtype.comp ((d.ρ.subaction u.U u.stable).act g) =
      (d.ρ.act g).comp u.U.subtype from rfl,
    Submodule.map_comp,onBand_span,onBand_span]
  rfl

def Quiet := ∀ g ∈ s.f.ker, ∀ x ∈ u.U, d.ρ.act g x = x

theorem silenced (h : Quiet u) : (plain u).silent :=
  fun g hg x => Subtype.ext (h g hg x.val x.property)

theorem quiet_tail (h : Quiet u) (c : GeneratorCoset s.G) : Quiet (carry u c) :=
  fun g hg => h (g : Tail.group c).val hg
end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
