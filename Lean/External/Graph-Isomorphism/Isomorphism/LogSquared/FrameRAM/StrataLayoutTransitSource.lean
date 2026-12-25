module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutTransit

@[expose] public section

/-! # Transport through a scalar fibre preserves every solution -/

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
namespace Transit

variable (t : Transit)

def label : t.a.joint →* Full t.child.v.P.T (Fin t.a.degree) :=
  (1 : t.a.joint →* (∀ i, t.child.v.P.T i)).prod t.a.act

theorem injective : Function.Injective t.label :=
  fun _ _ h => t.a.injective (congrArg Prod.snd h)

def before : Node where
  p := t.q.p
  Y := Fin t.a.degree
  z := t.child.z
  v := ⟨t.child.v.P,t.m,t.X,t.j.along t.label t.injective⟩
  B := ⟨_,_,_,t.bases.field,t.bases.coeff,t.bases.space⟩
  degree := t.a.degree
  act := t.old
  faithful := t.channel.hp

theorem exact : t.before.solutions = t.channel.f ⁻¹' t.child.solutions :=
  throughImage_set t.j.task t.channel.f t.scalar t.channel.sectionAt
    t.channel.section_right t.channel.section_one _ _

theorem restore (z : Option (GeneratorCoset t.child.H))
    (hz : answers z = t.child.solutions) :
    answers (t.channel.back z) = t.before.solutions :=
  (t.channel.exact_back z).trans ((congrArg (Set.preimage t.channel.f) hz).trans t.exact.symm)

end Transit
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
