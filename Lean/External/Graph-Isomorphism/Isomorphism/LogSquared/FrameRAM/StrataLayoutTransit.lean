module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutJointChannels
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutSubmit
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyRideRead

@[expose] public section

/-! # Restrict a scalar comparison to the actual image of its source -/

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
open GI.FiniteAlgebra.Dispatch

structure Transit where
  a : Junction
  m : ℕ
  X : Type
  j : Cyclic (ZMod a.q.p) a.joint m X
  bases : JobBases j
  scalar : scalarFibre j.task (a.next.comp j.incl).rangeRestrict

namespace Transit
variable (t : Transit)
abbrev q := t.a.q
abbrev f := t.a.next.comp t.j.incl
abbrev old := t.a.act.comp t.j.incl

def channel : Channel where
  G := t.j.H
  H := t.f.range
  m := t.a.degree
  n := t.q.degree
  p := t.old
  q := t.q.play.comp t.f.range.subtype
  hp := t.a.injective.comp t.j.injective
  hq := t.q.faithful.comp t.f.range.subtype_injective
  f := t.f.rangeRestrict
  onto := t.f.rangeRestrict_surjective
  s := t.j.seeds

def target : Cyclic (ZMod t.q.p) t.q.G t.m Unit where
  H := t.f.range
  incl := t.f.range.subtype
  injective := t.f.range.subtype_injective
  seeds := t.channel.seeds
  F := t.j.F
  V := t.j.V
  C := t.j.C
  task := throughImage t.j.task t.channel.f t.scalar t.channel.sectionAt
    t.channel.section_right t.channel.section_one
  x := t.j.x
  y := t.j.y
  size := t.j.size
  restore := fun _ => ()

def book : Bases (t.q.entry t.target) :=
  ⟨_,_,_,t.bases.field,t.bases.coeff,t.bases.space⟩

abbrev child := (t.q.stack t.target t.book).panel

end Transit
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
