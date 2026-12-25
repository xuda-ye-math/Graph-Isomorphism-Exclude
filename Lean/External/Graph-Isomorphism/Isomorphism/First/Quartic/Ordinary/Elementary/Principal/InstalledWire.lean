module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Wired
public import Isomorphism.First.Quartic.Ordinary.Residual.Invocation

@[expose] public section

/-!
# The installed auxiliary wire realizes all three channel identities
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration

namespace Installed

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e)
    (x : Window (a.site y)) (q : x.Question) (h : Live x q)
    (ha : ¬ q.request.task.topOnly x.F)
    (v : q.request.task.leaf.frame.V) (hv : q.request.task.leaf.job.origin = some v)
    (hs : q.request.branch = .active (.linear v hv) ha)

abbrev origin : Origin := ⟨⟨a.site y,x,q,h,ha⟩,v,hv,hs⟩

theorem wired : (origin a y x q h ha v hv hs).Wired := by
  intro w
  exact ⟨rfl,fun _ => rfl⟩

theorem channels : (origin a y x q h ha v hv hs).Channels :=
  (origin a y x q h ha v hv hs).wired_channels (wired a y x q h ha v hv hs)

end Installed

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
