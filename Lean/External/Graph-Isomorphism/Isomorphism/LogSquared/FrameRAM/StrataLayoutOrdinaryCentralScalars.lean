module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCentralList
public import Isomorphism.LogSquared.FrameRAM.PlaneOperators

@[expose] public section

/-! # Represent the base field in the prime kernel algebra -/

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
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
namespace Ordinary

variable {s : Session} (t : Ordinary s)

abbrev Op := End (ZMod s.p) t.d.V
abbrev fieldOps := t.centralList.ring
def forget : t.d.maps →ₐ[ZMod s.p] t.Op where
  toFun := t.d.includeMap
  map_add' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def constant : t.d.F →ₐ[ZMod s.p] t.Op where
  toFun x := t.forget (algebraMap t.d.F t.d.maps x)
  map_add' x y := by rw [map_add,map_add]
  map_zero' := by rw [map_zero,map_zero]
  map_one' := by rw [map_one,map_one]
  map_mul' x y := by rw [map_mul,map_mul]
  commutes' c := by
    apply LinearMap.ext
    intro x
    exact IsScalarTower.algebraMap_smul t.d.F c x

theorem has_scalars (x : t.d.F) : t.constant x ∈ t.fieldOps := by
  have h : x ∈ Submodule.span (ZMod s.p) (Set.range t.d.b) := t.d.b.span_eq.ge Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact t.centralList.unit_mem (t.d.unitAt j)
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange j)))
  | zero => rw [map_zero]; exact t.fieldOps.zero_mem
  | add _ _ _ _ h k => rw [map_add]; exact t.fieldOps.add_mem h k
  | smul r x _ h => rw [map_smul]; exact t.fieldOps.smul_mem h r

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
