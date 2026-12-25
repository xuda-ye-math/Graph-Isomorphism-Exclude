module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryMatrices
public import Isomorphism.LogSquared.FrameRAM.PlanePush
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupTail

@[expose] public section

/-! # Translate the target before restricting the acting group -/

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
variable {s : Session} (t : Ordinary s) (K : Subgroup s.G) (l : Seeds K) (g : s.G)

def translate : Ordinary (s.restrict K l) where
  d := t.d
  ρ := t.ρ.comap K.subtype
  x := t.x
  y := t.y.push (t.ρ.act g⁻¹).toLinearMap

theorem translated : (t.translate K l g).hit = (fun x : K => x.val*g) ⁻¹' t.hit := by
  ext x
  change t.ρ.subspaces.act t.x.U x.val = t.ρ.subspaces.act t.y.U g⁻¹ ↔
    t.ρ.subspaces.act t.x.U (x.val*g) = t.y.U
  constructor
  · intro a
    rw [t.ρ.subspaces.act_mul,a,← t.ρ.subspaces.act_mul,inv_mul_cancel,t.ρ.subspaces.act_one]
  intro a
  rw [← a,← t.ρ.subspaces.act_mul,mul_inv_cancel_right]

open Blocks.Sections
variable (c : GeneratorCoset s.G)

abbrev after := t.translate (Tail.group c) (Bands.Data.tailSeeds c) c.rep

theorem adjusted : (t.after c).hit = s.onto c ⁻¹' t.hit := translated t (Tail.group c) (Bands.Data.tailSeeds c) c.rep

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
