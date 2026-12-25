module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySimple
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryMotion
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryTranslate
public import GIReduce.LogSquared.Positions.TreeDualImageSections
public import GIReduce.LogSquared.Positions.TreeDualImageScalar
public import GIReduce.LogSquared.Positions.TreePassiveRoundPrimaryScalar

@[expose] public section

/-! # Splitting and scalarity on successive factors -/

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
variable {s : Session} (t : Ordinary s) (j : ℕ)

theorem delta_scalar : scalarOn s.δ (t.factor j).ρ := by
  let _ : CharP (t.factor j).d.F s.p :=
    charP_of_injective_algebraMap (algebraMap (ZMod s.p) (t.factor j).d.F).injective s.p
  exact primary_projective s.δ (t.factor j).ρ s.layer.primary (t.simple j)

abbrev Splitting := ∃ n, SplitAction t.ρ s.f n

theorem split_above (u : t.d.Flat) (hu : t.Stable u) (h : t.Splitting) :
    (t.above u hu).Splitting := by
  obtain ⟨n,a⟩ := h
  let _ : Module t.d.F (t.above u hu).d.V := (t.above u hu).d.space
  exact ⟨n,split_quotient t.ρ s.f (t.above u hu).ρ a u.U.mkQ
    u.U.mkQ_surjective (fun g x => (t.cover.down_mk hu g x).symm)⟩

theorem split_below (u : t.d.Flat) (hu : t.Stable u) (h : t.Splitting) :
    (t.below u hu).Splitting := by
  obtain ⟨n,a⟩ := h
  let _ : Module t.d.F (t.below u hu).d.V := (t.below u hu).d.space
  exact ⟨n,split_subspace t.ρ s.f (t.below u hu).ρ a u.U.subtype
    u.U.subtype_injective (fun _ _ => rfl)⟩

theorem stage_splits (h : t.Splitting) : (t.stage j).Splitting := t.split_above _ _ h

theorem factor_splits (h : t.Splitting) : (t.factor j).Splitting :=
  (t.stage j).split_below _ _ (t.stage_splits j h)

theorem factor_scalar (h : t.Splitting) : (t.factor j).Scalar := by
  obtain ⟨_,a⟩ := t.factor_splits j h
  exact split_scalar (t.factor j).ρ s.f a (t.simple j)

variable (c : GeneratorCoset s.G)
theorem scalar_after (h : t.Scalar) : (t.after c).Scalar :=
  fun g hg => h g.val hg

theorem reduced : scalarOn (s.tail c).δ ((t.factor j).after c).ρ :=
  fun g hg => t.delta_scalar j g.val hg

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
