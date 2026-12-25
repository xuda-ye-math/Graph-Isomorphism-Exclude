module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutTransitPay

@[expose] public section

/-! # Cyclic comparisons on a subgroup of the common product -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed

structure Comparison where
  a : Junction
  m : ℕ
  j : Cyclic (ZMod a.q.p) a.joint m Unit
  bases : JobBases j

namespace Comparison
variable (t : Comparison)
abbrev q := t.a.q
abbrev old := t.a.act.comp t.j.incl
abbrev f := t.a.next.comp t.j.incl
abbrev panel := activePanel t.q.d.b threshold t.q.count
def label : t.a.joint →* Full t.panel.T (Fin t.a.degree) :=
  (1 : t.a.joint →* (∀ i, t.panel.T i)).prod t.a.act

theorem injective : Function.Injective t.label :=
  fun _ _ h => t.a.injective (congrArg Prod.snd h)

def node : Node where
  p := t.q.p
  Y := Fin t.a.degree
  z := activeLimits t.q.d.b threshold
  v := ⟨t.panel,t.m,Unit,t.j.along t.label t.injective⟩
  B := ⟨_,_,_,t.bases.field,t.bases.coeff,t.bases.space⟩
  degree := t.a.degree
  act := t.old
  faithful := t.a.injective.comp t.j.injective

abbrev scalar := scalarFibre t.j.task t.f.rangeRestrict

def transit (h : t.scalar) : Transit := ⟨t.a,t.m,Unit,t.j,t.bases,h⟩

theorem same (h : t.scalar) : (t.transit h).before = t.node := rfl

abbrev bound := 2 * t.a.M^3 * t.m
end Comparison
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
