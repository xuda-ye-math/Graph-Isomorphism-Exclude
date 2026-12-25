module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Fields
public import GIMachine.Quartic.Affine.TopOnly.Visible
public import GIMachine.Quartic.Affine.Principal.Field

@[expose] public section

/-!
# Computing the ordered kernel on an active affine leaf

The paired columns use the supplied order, including repeated generators.
The reduction thus gives the precise generator list of the sliced group.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Image

abbrev Source.gamma (s : Source) := s.task.gamma s.x.F

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem gamma :
    PermList Γ (fun i => (u i).gamma.map (Jobs.cover (u i).N)) :=
  Affine.TopOnly.kernel h.leaf (fun i => (u i).view)
    (fun i => (u i).task.top (u i).x.F) h.degree h.top

theorem restricted :
    Affine.Data Γ (M := fun i => (u i).N.restrict (u i).gamma)
      (fun i => (Jobs.cover (u i).N).comp (listGroup (u i).gamma).subtype)
      (fun i => Affine.Principal.zeroJob ((u i).N.restrict (u i).gamma)) :=
  h.leaf.restrict (fun i => (u i).gamma) h.gamma (fun i => (u i).view)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
