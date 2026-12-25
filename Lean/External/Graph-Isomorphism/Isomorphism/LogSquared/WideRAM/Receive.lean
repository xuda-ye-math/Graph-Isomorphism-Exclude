module

public import Isomorphism.LogSquared.WideRAM.OldCoordinates

@[expose] public section

/-!
# Lifting the reply to the old single-row presentation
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

def received (x : Job) (a : x.Motion c w p) (b : (x.ticket hc a).val.Reply) :=
  a.data.receive (Room.copy x.j.left) (Room.copy x.j.right) le_rfl
    (a.ready hc).one.limit x.j.numbered x.j.cover.relations b

theorem Access.project_left (ha : Access Γ y a) (hy : Reads Γ y) :
    Word Γ (fun i => Pullback.coset
      (((y i).raw hc (a i)).onSource.comp (Wreath.map (Fin 1) (a i).data.embed))
      (Room.copy (y i).j.left)) := by
  have h := ha.joint_coset hc hy (fun i => (y i).j.left) hy.input.left
  apply h.congr
  intro i
  exact projected_coset
    (((y i).raw hc (a i)).onSource.comp (Wreath.map (Fin 1) (a i).data.embed))
    (Tables.Pair.embed (y i).j.cover.group) (y i).j.left

theorem Access.receive (ha : Access Γ y a) (hy : Reads Γ y)
    (b : ∀ i, ((y i).ticket hc (a i)).val.Reply)
    (hb : Word Γ (fun i => ((y i).ticket hc (a i)).val.wireReply (b i))) :
    Word Γ (fun i => Pullback.reply (y i).sample.t.faithful
      ((y i).received hc (a i) (b i))) := by
  let z := fun i => (y i).raw hc (a i)
  let u := fun i => (y i).sample.t.faithful
  let v := fun i => (z i).onSource
  let θ := fun i => Wreath.map (Fin 1) (a i).data.embed
  exact restore_word u v θ (fun i => (z i).relations) (fun i => Room.copy (y i).j.left)
    (points (fun i => (y i).sample) hy.input.n) (ha.shape hc hy).degree
    (fun i => (y i).sample.t.faithful_injective) (fun i => (z i).onSource_injective)
    b (ha.letters hc hy) (full_coset (y := y) _ hy.input.n hy.input.left)
    (ha.project_left hc hy) hb (fun i => Wreath.kerGenerators 1 (y i).j.cover.relations)
    (full_relations hy)

end Job

end GI.LogSquared.Wide.Wire
end
