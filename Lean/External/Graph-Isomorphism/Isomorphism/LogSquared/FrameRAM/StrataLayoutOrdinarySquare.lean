module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryMotion

@[expose] public section

/-! # Transport identities for a change of coordinates -/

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

section
variable {F G V W : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] (a : ProjectiveRight F G V)

theorem bySquare (b : V ≃ₗ[F] W) (g : G) (X Y : Submodule F V) :
    (X.map b.toLinearMap).map ((exchange a b).act g).toLinearMap = Y.map b.toLinearMap ↔
      X.map (a.act g).toLinearMap = Y := by
  have sq : ((exchange a b).act g).toLinearMap.comp b.toLinearMap =
      b.toLinearMap.comp (a.act g).toLinearMap := by
    apply LinearMap.ext
    intro v
    simp only [exchange,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rw [← Submodule.map_comp,sq,Submodule.map_comp]
  exact (Submodule.map_injective_of_injective (f := b.toLinearMap) b.injective).eq_iff

theorem atColumn {n : ℕ} (b : Basis (Fin n) F V) (g : G) (j : Fin n) :
    (exchange a b.equivFun).act g (Pi.single j 1) = b.equivFun (a.act g (b j)) := by
  simp only [exchange,LinearEquiv.trans_apply,Basis.equivFun_symm_single]

end

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
