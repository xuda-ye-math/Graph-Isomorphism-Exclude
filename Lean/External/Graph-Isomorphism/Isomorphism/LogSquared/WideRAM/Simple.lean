module

public import Isomorphism.LogSquared.WideRAM.Receive

@[expose] public section

/-!
# A complete successful exit

Projecting the old single-row answer removes its block point.
The last compression is performed on the old domain, even when
the auxiliary domain is empty.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}

variable (hc : c.prices.bits = Origin.bits w p)

variable {a : ∀ i, (y i).Motion c w p}
open GI.Quartic.Large.Linear.Engine (Sample)

open GI.Quartic.Large.Linear.Engine.Pairs (points toBase transport project)

theorem Access.reindex {β : Type} (ha : Access Γ y a) (g : β → α) :
    Access (Γ.reindex g) (y ∘ g) (fun i => a (g i)) :=
  ⟨ha.size.reindex g,fun t s hw hs => ha.image (g ∘ t) s hw hs⟩

theorem Access.finish (ha : Access Γ y a) (hy : Reads Γ y)
    (b : ∀ i, ((y i).ticket hc (a i)).val.Reply)
    (hb : Word Γ (fun i => ((y i).ticket hc (a i)).val.wireReply (b i))) :
    Word Γ (fun i => (y i).j.encodeReply ((y i).recover hc (a i) (b i))) := by
  let z := fun i => (y i).received hc (a i) (b i)
  let x := fun i => (y i).sample
  have h := transport (fun i => (x i).t.faithful) (fun i => (x i).base) z
    (points x hy.input.n) (fun g inc u hu => toBase (fun i => x (g i)) u
      (hy.input.n.weaken inc) hu) (ha.receive hc hy b hb)
  let π := fun i => Tables.Pair.base (y i).j.cover.group
  have a := h.congr fun i => project (y i).j.cover.group.subtype (π i) (z i)
  exact GI.Quartic.OrdinaryRAM.Regular.Rows.Paired.shorten (fun i => (y i).j.numbered)
    (fun i => (z i).map (GeneratorCoset.project (π i))) hy.input.n a

theorem simple (P : Projections c w) (e r : ℕ)
    (hf : ∀ d h (u : Faithful.Input d), u.Good (f d h u)) : Simple P f e hc r := by
  intro β Δ y hy a ha
  apply one_call hc a r hy hf (ha.write hc hy)
  intro γ g hb
  exact (ha.reindex g).finish hc (hy.reindex g)
    (fun i => (y (g i)).responses P f e ((y (g i)).ticket hc (a (g i)))) hb

end Job

end GI.LogSquared.Wide.Wire
end
