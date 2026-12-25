module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyReturn
public import Isomorphism.LogSquared.FrameRAM.ChannelRead
public import GIReduce.LogSquared.Positions.TreePassiveRoundPairedState

@[expose] public section

/-! # Install the surviving product with its exact order and width limits -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.Vector.Source
attribute [local instance] jointDefect_normal
variable (a : Assembly)

theorem solvable : Group.IsSolvable a.s.π.ker := by
  let _ := a.s.radical
  exact remainder_solvable a.s.q a.s.P a.s.cut

theorem completeGap : Gap a.s.v.axes ⊤ a.s.v.z.t := by
  let _ : Group.IsSolvable a.s.v.passiveMap.range := a.s.hs
  exact Passive.absolute _ _ a.s.v.passiveMap a.s.gap

abbrev index := fun j : a.s.live => j.val
theorem index_inj : Function.Injective a.index := Subtype.val_injective
abbrev mass := pairMass a.s.P a.index a.pairs

structure Scene where
  a : Assembly
  t : ℕ
  facts : PolarFacts
  small : Small (t^14) a.s.v.H

namespace Scene
variable (d : Scene)
abbrev src := d.a.s.v
abbrev limits := nextLimits d.src.z 1 (d.t^14) d.a.mass
abbrev kernel := d.a.s.kernelBound d.a.main d.a.c d.a.cp d.facts

def panel : Panel d.limits :=
  nextPanel d.src.v d.a.s.q (MatrixImage.onto d.src) d.a.s.P d.a.index d.a.index_inj
    d.a.pairs d.kernel d.a.main d.a.completeGap d.small

def price : Projection d.src.v d.panel (pairRate 1) :=
  nextPrice d.src.v d.a.s.q (MatrixImage.onto d.src) d.a.s.P d.a.index d.a.index_inj
    d.a.pairs d.kernel d.a.main d.a.completeGap d.small

def inheritPanel (w : PanelState d.src.p (d.t^14) d.src.v.P) :
    PanelState d.src.p (d.t^14) d.panel :=
  afterPair d.src.v d.a.s.q (MatrixImage.onto d.src) d.a.s.P d.a.index d.a.index_inj
    d.a.pairs d.kernel d.a.main d.a.completeGap d.small w
end Scene

def scene {t W B j r : ℕ} (m : Meter t W B j r a.s.v.profile) (facts : PolarFacts) :
    Scene := by
  let _ : Group.IsSolvable a.s.v.passiveImage := a.s.hs
  exact ⟨a,t,facts,a.s.v.v.smallGroup m.panel.axes Small.of_solvable⟩
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
