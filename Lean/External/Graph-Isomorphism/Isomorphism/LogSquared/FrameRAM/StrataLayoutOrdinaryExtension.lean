module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCentralField
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryFieldDegree
public import Isomorphism.LogSquared.FrameRAM.PlaneExtension

@[expose] public section

/-! # Extend by the displayed operator field, without a field search -/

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

variable (r : t.Live) (h : t.Central)

def extension : t.d.Extension := by
  letI : Fintype t.centralList.V := Moves.points t.centralList
  letI : Finite t.fieldOps := t.centralList.finiteRing
  letI : Field t.fieldOps := (t.kernel_field r h).toField
  letI : Algebra t.d.F t.fieldOps := t.embed.toRingHom.toAlgebra
  exact { E := t.fieldOps
          tower := IsScalarTower.of_algebraMap_eq (fun x => (t.embed.commutes x).symm)
          m := t.centralList.frame.opData.dimension
          b := t.centralList.frame.opBasis }

theorem prime_degree : finrank (ZMod s.p) t.fieldOps ≤ finrank (ZMod s.p) t.scalars := by
  have u : t.fieldOps.toSubmodule ≤
      (t.scalars.toSubmodule.restrictScalars (ZMod s.p)).map t.forget.toLinearMap := t.ops_le
  exact (Submodule.finrank_mono u).trans (Submodule.finrank_map_le _ _)

theorem relative_degree : (t.extension r h).degree ≤ s.M := by
  let e := t.extension r h
  have u : finrank (ZMod s.p) e.E ≤ finrank (ZMod s.p) t.scalars := t.prime_degree
  rw [← Module.finrank_mul_finrank (ZMod s.p) t.d.F e.E,
    ← Module.finrank_mul_finrank (ZMod s.p) t.d.F t.scalars] at u
  exact (Nat.le_of_mul_le_mul_left u Module.finrank_pos).trans (t.scalar_degree h.reduced)

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
