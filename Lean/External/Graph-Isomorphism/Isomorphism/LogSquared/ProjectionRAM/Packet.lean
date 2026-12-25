module

public import Isomorphism.LogSquared.ProjectionRAM.Mapped
public import Isomorphism.LogSquared.ProjectionRAM.Test
public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Test

@[expose] public section

/-! # Prepare the diagonal request from the current unprojected coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Faithful.Layer GI.Simple GI.Tables.Fixed
open GI.Enumeration.Inflation (orderPower)
open GI.RAM.QuarticProjection.SingleExponential.Chief (SectionData ready Case)
open GI.RAM.QuarticProjection.Inflation.Chief (View)
open GI.RAM.First.Affine.Chart
namespace Selected
variable {x : α → Case}
open GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.QuarticProjection.Inflation.Chief (generators restored)
variable (main : GI.CFSG) (K : GI.LogSquared.Cyclic.Block)

abbrev pair (u : Case) := u.z.data.answer.getD ⟨[],1⟩
abbrev packet (u : Case) := Chief.packet (action main u) (pair u) u.N
abbrev request (u : Case) := WindowCall.request (packet main u) (Chief.two _ _ _)

structure Seen (Γ : Context α) (x : α → Case) : Prop where
  shown : Shown Γ x
  blocks : Num Γ (fun i => (x i).t.q)
  pairs : Word Γ (fun i => GI.RAM.QuarticProjection.Cyclic.pairs (x i).t (x i).z.data)

namespace Seen
variable (h : Seen Γ x)
include h

theorem reindex {β : Type} (f : β → α) : Seen (Γ.reindex f) (fun i => x (f i)) :=
  ⟨h.shown.reindex f,h.blocks.reindex f,h.pairs.reindex f⟩

theorem points : Num Γ (fun a => (x a).t.points) :=
  h.blocks.add (h.blocks.mul h.shown.size)

theorem small : Num Γ (fun a => (x a).t.q + (x a).t.q * (action main (x a)).n) :=
  h.blocks.add (h.blocks.mul (h.shown.count main))

theorem gens : PermList Γ (fun a => (number main (x a)).gens.map (number main (x a)).action) :=
  generators (fun a => locals main (x a)) (h.shown.count main) h.blocks (h.shown.ambient main)

theorem source :
    Word Γ (fun a => Pullback.coset (Wreath.square (x a).t.faithful) (pair (x a))) :=
  Pullback.content (fun a => Wreath.square (x a).t.faithful)
    (fun a => (x a).z.data.answer) (h.points.add h.points) h.pairs

theorem image :
    Word Γ (fun a => Pullback.coset ((Inflated.square (number main (x a))).action.comp
      ((Inflated.image (x a).t (action main (x a))).prodMap
        (Inflated.image (x a).t (action main (x a))))) (pair (x a))) :=
  h.shown.mapped main h.blocks (fun a => pair (x a)) h.source

theorem send : Word Γ (fun i => (packet main (x i)).payload.encode) :=
  GI.RAM.QuarticProjection.Inflation.Chief.test
    (d := fun i => Inflated.degree (x i).d (x i).N) (G := fun i => (x i).t.Source)
    (H := fun i => Inflated.Target (x i).t (action main (x i)))
    (n := fun i => (x i).t.q + (x i).t.q * (action main (x i)).n)
    (fun i => number main (x i)) (h.small main) (h.gens main)
    (fun i => Inflated.image (x i).t (action main (x i))) (fun i => pair (x i)) (h.image main)

end Seen
end Selected

end GI.LogSquared.ProjectionRAM
end
