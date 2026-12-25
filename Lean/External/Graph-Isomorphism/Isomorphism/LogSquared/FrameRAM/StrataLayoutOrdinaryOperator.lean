module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySection
public import Isomorphism.LogSquared.FrameRAM.PlaneWindowRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquation

@[expose] public section

/-! # A genuine prime-field conjugation on the field-linear operators -/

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
variable {s : Session} (t : Ordinary s) (u : t.d.Flat)

abbrev conjugation : LinearRight (ZMod s.p) s.G t.d.maps where
  act g := (t.ρ.conjugation.act g).restrictScalars (ZMod s.p)
  act_one := t.ρ.conjugation.act_one
  act_mul := t.ρ.conjugation.act_mul

theorem preserve {R L : t.d.sub} (hr : t.cover.Stable R) (hl : t.cover.Stable L) :
    t.conjugation.Stable ((window R L).restrictScalars (ZMod s.p)) := by
  let W := (window R L).restrictScalars (ZMod s.p)
  have a (g : s.G) : t.conjugation.subspaces.act W g ≤ W := by
    rintro _ ⟨T,hT,rfl⟩ v hv
    change t.ρ.conjugation.act g T v ∈ L
    rw [t.ρ.conjugation_apply]
    obtain ⟨x,hx,rfl⟩ := (hr g).ge hv
    change t.ρ.act g (T ((t.ρ.act g).symm (t.ρ.act g x))) ∈ L
    rw [LinearEquiv.symm_apply_apply]
    exact (hl g).le ⟨_,hT x hx,rfl⟩
  intro g
  refine le_antisymm (a g) ?_
  have he : t.conjugation.subspaces.act (t.conjugation.subspaces.act W g⁻¹) g = W := by
    rw [← t.conjugation.subspaces.act_mul,inv_mul_cancel,t.conjugation.subspaces.act_one]
  exact he.ge.trans (Submodule.map_mono (a g⁻¹))

abbrev start := t.x.project u
abbrev finish := t.y.project u

def point : Equation s where
  V := t.d.maps
  n := t.d.width * t.d.width * t.d.e
  b := t.d.opRows
  E := {
    linear := t.conjugation
    delta := fun g => t.conjugation.act g (t.start u) - t.start u
    law := by
      intro g z
      simp only [t.conjugation.act_mul,map_sub,sub_add_sub_cancel]
    target := t.finish u - t.start u }

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
