module

public import Isomorphism.First.Quartic.Ordinary.RowMatch.Packet

@[expose] public section

/-!
# Pulling a matching answer back to its input coset

The projected answer is clipped in the top degree, multiplied on
the right by the projected offset and lifted along the same ordered
generating list. Compression is performed in the cover degree.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus.Match

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.RAM.ShortRead

variable {α : Type} {Γ : Context α} {d m s n : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)]
    {x : ∀ a, Matching.Problem (d a) (m a) (s a) (n a) (G a)}

theorem translate {H : α → Type} [∀ a, Group (H a)]
    (u : ∀ a, G a →* Perm (m a)) (f : ∀ a, H a →* G a)
    (p : ∀ a, G a) (z : ∀ a, Linked.Answer (H a)) (hm : Num Γ m)
    (hp : Scan.Table Γ (fun a => u a (p a)))
    (hz : Word Γ (fun a => Solvable.reply ((u a).comp (f a)) (z a))) :
    Word Γ (fun a => Solvable.reply (u a) (Matching.Problem.translate (p a)
      ((z a).map (GeneratorCoset.project (f a))))) := by
  apply (Solvable.shift u f p z hm hp hz).congr
  intro a
  cases z a <;> rfl

namespace Known

variable (h : Known Γ x)
    (z : ∀ a, Linked.Answer (x a).Q)
    (hz : Word Γ (fun a => QuarticJoined.reply (x a).numbered (z a)))
include h hz

theorem expand :
    Word Γ (fun a => Solvable.reply (MonoidHom.id (Perm (s a)))
      ((x a).expand ((x a).truncate (z a)))) :=
  translate (fun _ => MonoidHom.id _) (fun a => (x a).Q.subtype)
    (fun a => (x a).top (x a).coset.rep) (fun a => (x a).truncate (z a))
    h.topDegree h.topOffset (clip z h.topDegree hz)

theorem pullAnswer :
    Word Γ (fun a => Solvable.reply (x a).cover ((x a).pull (z a))) := by
  let v := fun a => MonoidHom.id (Perm (s a))
  let b := fun a => (x a).expand ((x a).truncate (z a))
  have hw := h.expand z hz
  have ha := Pullback.pull (fun a => (x a).cover) v (fun a => (x a).faithful)
    (fun _ _ _ e => e) (fun a => (x a).top) (fun a => (x a).coset)
    (fun a => (b a).getD ⟨[],1⟩) h.degree h.topDegree (Word.append h.cover h.offset)
    (Word.append h.top h.topOffset) (Pullback.content v b h.topDegree hw)
  apply (hw.iteTop ((Word.bit Γ true).append ha) (Word.bit Γ false)).congr
  intro a
  dsimp only [Matching.Problem.pull,b]
  cases (x a).expand ((x a).truncate (z a)) <;> rfl

theorem restore [∀ a, DecidableEq (G a)] :
    Word Γ (fun a => Solvable.reply (x a).cover ((x a).restore (z a))) :=
  QuarticProjection.Cyclic.shorten (fun a => (x a).cover) (fun a => (x a).faithful)
    (fun a => (x a).test) (fun a => (x a).test_spec) (fun a => (x a).pull (z a))
    h.degree (h.pullAnswer z hz)

end Known

end GI.RAM.Quartic.Focus.Match

