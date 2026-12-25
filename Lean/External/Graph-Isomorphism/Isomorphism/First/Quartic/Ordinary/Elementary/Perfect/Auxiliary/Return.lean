module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Rebase
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Shorten

@[expose] public section

/-!
# Returning a normalized orbit reply to the original action

The chart receives a single query. Clip the incoming list exactly
as in the query, undo the pivot, pull the coset back along the
simultaneous embedding and compress in the original point order.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary

namespace Source

variable (u : Source)

abbrev chartView := ShortRead.Pullback.numbered u.Cover.subtype u.Cover.subtype_injective

abbrev chartPull (c : u.ChartAnswer) : u.N.Raw :=
  c.map (pullCoset u.enter u.N.gens [] u.N.domain (chartDomain u.Cover))

abbrev translated (v : u.ChartCoset) (c : u.ChartAnswer) : u.ChartAnswer :=
  (u.question v).restore u.theta (u.shifts v) (Linked.Input.clip u.dim c)

abbrev recovered (v : u.ChartCoset) (c : u.ChartAnswer) : u.N.Raw :=
  u.s.shortened (u.chartPull (u.translated v c))

theorem recovered_eq (v : u.ChartCoset) (c : u.ChartAnswer) :
    u.recovered v c = (u.w.orbitFinish u.s.gamma u.base u.π u.readout (u.translated v c)).data :=
  rfl

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

theorem pullChart (c : ∀ i, (u i).ChartAnswer)
    (hc : Word Γ (fun i => Jobs.response (u i).Cover.subtype (c i))) :
    Word Γ (fun i => Jobs.vectorReply (u i).N ((u i).chartPull (c i))) :=
  Principal.Response.pulledVia (fun i => (u i).s.baseView) (fun i => (u i).chartView)
    (fun i => (u i).N.gens) (fun i => (u i).enter)
    (fun _ => []) h.seed.degree (h.chartDegree hw)
    (fun i => Jobs.cover (u i).N) (fun i => (u i).Cover.subtype)
    (fun i => (u i).s.base_act) (fun i => ShortRead.Pullback.numbered_act
      (u i).Cover.subtype (u i).Cover.subtype_injective)
    h.seed.perms (h.oldSide hw) (PermList.empty _) c hc

variable (v : ∀ i, (u i).ChartCoset)
    (hv : Word Γ (fun i => ShortRead.Pullback.coset (u i).Cover.subtype (v i)))
include hv

theorem recovered (c : ∀ i, (u i).ChartAnswer)
    (hc : Word Γ (fun i => Jobs.response (u i).Cover.subtype (c i))) :
    Word Γ (fun i => Jobs.vectorReply (u i).N ((u i).recovered (v i) (c i))) := by
  have hclip := Principal.Response.clip (fun i => (u i).Cover.subtype) c
    (h.chartDegree hw) hc (h.chartDegree hw)
  have ht := h.restored hw v hv _ hclip
  exact h.basic.shorten _ (h.pullChart hw (fun i => (u i).translated (v i) (c i)) ht)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
