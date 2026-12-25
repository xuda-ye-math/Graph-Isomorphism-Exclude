module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.PortView
public import Isomorphism.First.Quartic.First.Linear.Jobs.Active

@[expose] public section

/-!
# One port identity for every kind of principal question
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration

namespace Origin

variable (z : Origin)

abbrev payload : GI.Faithful.Ordinary.Frame.Enumeration.Linear z.a.R z.a.t z.a.hd z.a.k :=
  ⟨z.x.u,z.x.F,z.x.exact,z.x.scope,z.equation,z.live.inside⟩

abbrev packet (w : LinearSolver.Question z.equation) :=
  Jobs.principal z.payload w

abbrev port (w : LinearSolver.Question z.equation) :=
  LinearSolver.port (Mixed.included (.inl z.a.y) z.a.L.linear) z.a.y.reached
    rfl z.x.exact z.x.scope z.equation z.live.inside (z.x.edges z.equation z.live.inside) w

def Wired : Prop :=
  ∀ w : LinearSolver.Question z.equation, z.PortView (z.port w)
    (true :: true :: (z.packet w).input) (z.packet w).output

theorem wired_channels (wire : z.Wired) : z.Channels := by
  apply z.packet_channels
  · exact fun a x y => wire (.compare a x y)
  · exact fun a => wire (.probe a)
  · exact fun b v h => wire (.preliminary b v h)

end Origin

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
