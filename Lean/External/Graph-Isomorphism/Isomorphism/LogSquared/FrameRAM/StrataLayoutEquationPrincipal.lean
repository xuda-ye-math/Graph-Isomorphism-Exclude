module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationScalarPlane
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationRestore
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutVectorCaseFactor
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutVectorCaseInput

@[expose] public section

/-! # Identify the quotient equation with a single exact vector transporter -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {s : Session} (d : Equation s)
variable (a : d.Central) (live : ¬ d.silent) (l : List s.G) (hl : listGroup l = d.periods)
    (v : d.V)

def transport : VectorCase s :=
  VectorCase.factor (d.flat a live l hl) (d.linear a live)
    (d.stable_flat a live l hl) v (d.y + v)

theorem transport_iff (hv : ∀ g, d.f g - (d.ρ.act g v - v) ∈ d.offsets) :
    (d.transport a live l hl v).exactSet = (d.trim l hl).up.fibre := by
  ext g
  change d.offsets.mkQ (d.ρ.act g v) = d.offsets.mkQ (d.y + v) ↔
    d.offsets.mkQ (d.f g) = d.offsets.mkQ d.y
  have e : d.offsets.mkQ (d.f g) = d.offsets.mkQ (d.ρ.act g v - v) :=
    (Submodule.Quotient.eq d.offsets).mpr (hv g)
  rw [map_add,e,map_sub,sub_eq_iff_eq_add]

theorem transport_scalar : (d.transport a live l hl v).request.Scalar := by
  apply VectorCase.scalar_factor
  intro k hk
  let T : (d.plane a live).F := (⟨_,d.represented k hk⟩ : d.operatorList.ring)
  have ne : T ≠ 0 := by
    intro he
    have z : d.ρ.act k = 0 := congrArg (fun u : d.operatorList.ring => u.val) he
    apply live
    intro g _ x
    have t (y : d.V) : y = 0 := by
      have u : d.ρ.act k (d.ρ.act k⁻¹ y) = y := d.ρ.vectors.inv_act _ _
      rw [z,LinearMap.zero_apply] at u
      exact u.symm
    exact (t _).trans (t _).symm
  exact ⟨Units.mk0 T ne,fun _ => rfl⟩

theorem transport_size : (d.transport a live l hl v).d.n ≤ d.n :=
  (d.trim l hl).less d
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
