module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryDifferences
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryGapBound
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationInside

@[expose] public section

/-! # Generate the narrow space and certify its invariance -/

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
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
variable {s : Session} (t : Ordinary s) (u : t.d.Flat)
variable (h : t.Stable u) (e : t.Fixed u)

abbrev small := Gap.primeSource t.d t.x.U u.U
abbrev pieces :=
  Fiber.slice (BasisRAM.axes t.d.opRows) LinearMap.id
    (u.candidates (t.base u)) ((t.sides u).candidates u)

theorem generate : rowSpan (ZMod s.p) (t.pieces u) = t.small u := by
  rw [pieces,Fiber.slice_span,Plane.Flat.candidates_span,Plane.Flat.candidates_span]
  rfl

include h e in
theorem invariant : t.conjugation.Stable (t.small u) := by
  intro g
  let A := (window (t.x.U ⊔ u.U) u.U).restrictScalars (ZMod s.p)
  let B := (window u.U (t.x.U ⊓ u.U)).restrictScalars (ZMod s.p)
  have a : A.map (t.conjugation.act g) = A := t.preserve (t.upper u e) h g
  have b : B.map (t.conjugation.act g) = B := t.preserve h (t.lower u e) g
  change (A ⊓ B).map (t.conjugation.act g) = A ⊓ B
  rw [Submodule.map_inf _ (t.conjugation.bijective g).1,a,b]

def narrow : (t.errorSpace u e).up.Slice where
  U := (t.small u).map (t.errorSpace u e).U.mkQ
  stable := by
    intro g
    let c := t.errorSpace u e
    change ((t.small u).map c.U.mkQ).map (c.up.ρ.act g) = _
    have he : (c.up.ρ.act g).comp c.U.mkQ = c.U.mkQ.comp (t.conjugation.act g) := rfl
    erw [← Submodule.map_comp,he,Submodule.map_comp,
      show (t.small u).map (t.conjugation.act g) = t.small u from t.invariant u h e g]
  rows := (t.pieces u).map (t.errorSpace u e).U.mkQ
  spans := by
    have a := row_span_map (t.pieces u) (t.errorSpace u e).U.mkQ
    erw [t.generate] at a
    exact a

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
