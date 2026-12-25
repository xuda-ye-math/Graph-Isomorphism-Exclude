module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationOperatorField
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationOffsets
public import Isomorphism.LogSquared.FrameRAM.PlaneImages

@[expose] public section

/-! # The whole period space is closed under the effective field -/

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

attribute [local instance] finite

theorem closed (T : End (ZMod s.p) d.V) (ht : T ∈ d.scalars) :
    ∀ x ∈ d.offsets, T x ∈ d.offsets := by
  induction ht using Algebra.adjoin_induction with
  | mem v hv =>
    obtain ⟨k,rfl⟩ := hv
    exact fun x hx => (d.offset_stable k.val).le ⟨x,hx,rfl⟩
  | algebraMap r => exact fun _ hx => d.offsets.smul_mem r hx
  | add _ _ _ _ a b => exact fun _ hx => d.offsets.add_mem (a _ hx) (b _ hx)
  | mul _ _ _ _ a b => exact fun _ hx => a _ (b _ hx)

variable (a : d.Central) (live : ¬ d.silent)
abbrev plane := d.operatorList.plane (d.field a live)

def linear : LinearRight (d.plane a live).F s.G (d.plane a live).V where
  act g := {
    toFun := d.ρ.act g
    map_add' := map_add _
    map_smul' c x := LinearMap.congr_fun (d.commute_ring a c g) x }
  act_one := d.ρ.act_one
  act_mul := d.ρ.act_mul

def flat (l : List s.G) (hl : listGroup l = d.periods) : (d.plane a live).Flat where
  U := {
    carrier := (d.offsets : Set d.V)
    zero_mem' := d.offsets.zero_mem
    add_mem' := d.offsets.add_mem
    smul_mem' := fun c x hx => d.closed _ (d.representable c.property) x hx }
  rows := d.periodValues l
  spans := d.period_span l hl

theorem stable_flat (l : List s.G) (hl : listGroup l = d.periods) :
    (d.linear a live).Stable (d.flat a live l hl).U := by
  intro g
  ext x
  exact SetLike.ext_iff.mp (d.offset_stable g) x
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
