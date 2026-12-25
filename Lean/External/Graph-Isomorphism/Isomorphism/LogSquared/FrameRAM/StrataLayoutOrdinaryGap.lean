module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryOperatorClass

@[expose] public section

/-! # A projection difference induces a map from R modulo U to U modulo L -/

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
namespace Gap
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R U L : Submodule F V)

abbrev space := window R U ⊓ window U L
abbrev rows := ↥R ⧸ U.submoduleOf R
abbrev cols := U.map L.mkQ

def value (T : space R U L) : ↥R →ₗ[F] ↥(cols U L) :=
  (L.mkQ.comp (T.val.domRestrict R)).codRestrict (cols U L)
    (fun x => ⟨_,T.property.1 x.val x.property,rfl⟩)

def descend (T : space R U L) : rows R U →ₗ[F] ↥(cols U L) :=
  (U.submoduleOf R).liftQ (value R U L T) (by
    intro x hx
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero L).mpr (T.property.2 x.val hx)))

def sample : space R U L →ₗ[F] (rows R U →ₗ[F] ↥(cols U L)) where
  toFun := descend R U L
  map_add' T S := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (U.submoduleOf R).mkQ_surjective x
    exact Subtype.ext (map_add L.mkQ (T.val v.val) (S.val v.val))
  map_smul' c T := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (U.submoduleOf R).mkQ_surjective x
    exact Subtype.ext (map_smul L.mkQ c (T.val v.val))

theorem vanishes (T : space R U L) (h : sample R U L T = 0) : T.val ∈ window R L := by
  intro v hv
  exact (Submodule.Quotient.mk_eq_zero L).mp (congrArg Subtype.val
    (LinearMap.congr_fun h ((U.submoduleOf R).mkQ ⟨v,hv⟩)))

end Gap

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
