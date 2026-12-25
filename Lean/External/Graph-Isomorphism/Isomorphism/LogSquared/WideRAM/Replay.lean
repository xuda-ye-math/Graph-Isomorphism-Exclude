module

public import Isomorphism.LogSquared.WideRAM.Work
public import Isomorphism.LogSquared.WideRAM.Selection
public import Isomorphism.LogSquared.WideRAM.OrbitTest

@[expose] public section

/-!
# Inputs and scripts on both families of exact frames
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

abbrev Dialogue (c : Rules) (w : ℕ) (x : Job) :=
  Query (fun z : x.Ask c w => z.val.Reply) x.j.Reply

structure Reads (Γ : Context α) (y : α → Job) : Prop where
  scale : Num Γ (fun i => (Scales.mk (y i).d).P)
  degree : Num Γ (fun i => (y i).d)
  packet : Word Γ (fun i => (y i).j.payload.encode)
  key : Word Γ (fun i => FrameTable.Promotion.key (y i).F.owner)
  gen : PermList Γ (fun i => FrameTable.roots (y i).F)
  carried : TopData Γ (fun i => (y i).F)

theorem Reads.reindex {β : Type} (h : Reads Γ y) (g : β → α) :
    Reads (Γ.reindex g) (y ∘ g) :=
  ⟨h.scale.reindex g,h.degree.reindex g,h.packet.reindex g,h.key.reindex g,
    Word.reindex h.gen g,h.carried.reindex g⟩

def Replay (Γ : Context α) (y : α → Job) (P : Projections c w) (f : Responses)
    (e : ℕ) (a : ∀ i, (y i).Dialogue c w) : Prop :=
  Plays Γ (fun i => events (a i) ((y i).responses P f e) ((y i).exchange P f e))
    (fun i => (y i).j.encodeReply ((a i).run ((y i).responses P f e)))

theorem Replay.charged {a b : ∀ i, (y i).Dialogue c w} (h : Replay Γ y P f e a)
    (k : α → ℕ) (eq : ∀ i, b i = .charge (k i) (a i)) :
    Replay Γ y P f e b := by
  rw [funext eq]
  exact h

theorem Replay.split {a : ∀ i, (y i).Dialogue c w}
    {H : α → Prop} (ht : Num Γ (fun i => bit (H i)))
    (yes : ∀ {β : Type} (g : β → α), (∀ i, H (g i)) →
      Replay (Γ.reindex g) (y ∘ g) P f e (fun i => a (g i)))
    (no : ∀ {β : Type} (g : β → α), (∀ i, ¬ H (g i)) →
      Replay (Γ.reindex g) (y ∘ g) P f e (fun i => a (g i))) :
    Replay Γ y P f e a :=
  Plays.ifTest ht (fun g h => yes g h) (fun g h => no g h)

end Job

end GI.LogSquared.Wide.Wire
end
