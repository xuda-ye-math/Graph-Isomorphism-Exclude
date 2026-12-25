module

public import Isomorphism.LogSquared.FrameRAM.PlaneImages
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutVectorCaseVisible

@[expose] public section

/-! # Scalar characters on quotients of displayed planes -/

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
open GI.LogSquared.Coordinates GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Correction
namespace VectorCase
variable {s : Session} {b : Plane s.p} (U : b.Flat) (ρ : LinearRight b.F s.G b.V)
    (h : ρ.Stable U.U) (x y : b.V)

def factor : VectorCase s where
  d := U.up
  ρ := ρ.quotient U.U h
  x := U.sub.mkQ x
  y := U.sub.mkQ y

theorem on_factor (g : s.G) :
    g ∈ (factor U ρ h x y).exactSet ↔ U.sub.mkQ (ρ.act g x) = U.sub.mkQ y := Iff.rfl

theorem scalar_factor
    (a : ∀ k ∈ s.f.ker, ∃ c : b.Fˣ, ∀ v, ρ.act k v = (c : b.F) • v) :
    (factor U ρ h x y).request.Scalar := by
  intro k hk
  obtain ⟨c,hc⟩ := a k hk
  refine ⟨c,?_⟩
  intro z
  obtain ⟨v,rfl⟩ := U.U.mkQ_surjective z
  exact (congrArg U.U.mkQ (hc v)).trans (map_smul _ _ _)
end VectorCase
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
