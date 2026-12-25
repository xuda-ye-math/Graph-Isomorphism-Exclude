module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Generators
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Conjugate
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Probe

@[expose] public section

/-!
# The invisible rows from the stored kernel answer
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

namespace Source

variable (s : Source)

abbrev base := s.task.principalAnchor s.x.F
abbrev compressed (b : s.Probe) :=
  probeRows s.N s.gamma s.base (fun _ _ => b)
abbrev translated (b : s.Probe) :=
  transfer s.N s.gamma s.task.leaf.simple s.task.leaf.positive s.base (s.compressed b)
abbrev invisible (b : s.Probe) :=
  allRows s.N s.gamma s.base (fun _ _ => b) s.task.leaf.simple s.task.leaf.positive s.quotient

theorem probe_view (a : s.Label) : Jobs.cover (s.probeFrame a) = s.overKernel :=
  (s.view.probe s.gamma a).numbered_eq

theorem probe_reply (a : s.Label) (b : s.Probe) :
    Jobs.vectorReply (s.probeFrame a) b = Jobs.response s.overKernel b :=
  congrArg (fun f => Jobs.response f b) (s.probe_view a)

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem alignment (a b : ∀ i, (u i).Label)
    (ha : Word Γ (fun i => (u i).projection (a i)))
    (hb : Word Γ (fun i => (u i).projection (b i))) :
    Scan.Table Γ (fun i => Jobs.cover (u i).N ((u i).align (a i) (b i))) :=
  h.leaf.typeAlign (fun i => (u i).view) (fun i => (u i).gamma)
    (fun i => (u i).task.leaf.simple) (fun i => (u i).task.leaf.positive) h.count a ha b hb

variable (b : ∀ i, (u i).Probe)
    (hb : Word Γ (fun i => Jobs.response (u i).overKernel (b i)))

include hb

theorem compressed :
    PermList Γ (fun i => ((u i).compressed (b i)).map (u i).overKernel) :=
  Response.reduced (fun i => (u i).overKernel) b h.leaf.degree hb
    (fun i => ((u i).probeFrame (u i).base).domain)
    (fun i => (u i).view.faithful.comp (u i).kernel.subtype_injective)

theorem translated (a : ∀ i, (u i).Label)
    (ha : Word Γ (fun i => (u i).projection (a i))) :
    PermList Γ (fun i => ((u i).translated (b i) (a i)).map (u i).overKernel) :=
  Response.conjugate (fun i => Jobs.cover (u i).N) (fun i => (u i).kernel)
    (fun i => (u i).align (u i).base (a i)) (fun i => (u i).compressed (b i))
    h.leaf.degree (h.alignment _ a h.anchor ha) (h.compressed b hb)

theorem allRows :
    Word Γ (fun i => Batch.encode ((u i).invisible (b i)) (u i).image) := by
  let k := fun i => (u i).roster.length
  let a := fun w : Σ i, Fin (k i) => (u w.1).roster.get w.2
  have h0 := h.liftFin k
  have ha := h0.projection Sigma.snd (Num.finIndex Γ k)
  have hw := h0.translated (fun w => b w.1) (hb.liftFin k) a ha
  have hs := h0.patchesAt printImage a h.indexAt
    (fun w => (u w.1).translated (b w.1) (a w)) hw
  exact Batch.collect (fun i => (u i).roster)
    (fun i a => ((u i).translated (b i) a).map ((u i).single a))
    (fun i => (u i).image) h.count hs

theorem invisible :
    PermList Γ (fun i => ((u i).direct (b i)).invisible.map
      ((u i).direct (b i)).view.ρ.toPerm) :=
  (h.allRows b hb).congr fun i => (u i).image_list ((u i).invisible (b i)) (b i)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
