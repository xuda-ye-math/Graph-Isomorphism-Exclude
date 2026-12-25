module

public import Isomorphism.First.Quartic.Ordinary.RowMeet.Packet

@[expose] public section

/-!
# Pulling a meeting back to the original action

Both input cosets are kept in their unprojected form. The reduced
answer lives on the enlarged hull, and its pullback uses the actual
generator list of the first coset.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel.Cuts

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.RAM.Quartic.Aligned.Common
open GI.Faithful GI.Faithful.Linked GI.Height.Alignment

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}
    [∀ i, DecidableEq (p i).G] [∀ i, Finite (p i).G]
    {T : ∀ i, (p i).x.Cuts} (h : Cuts Γ T)
include h

variable (A : ∀ i, GeneratorCoset (p i).G)
    (ha : Word Γ (fun i => Pullback.coset (p i).u (A i)))
include ha

theorem image :
    Word Γ (fun i => Pullback.coset ((p i).x.permutation.comp (p i).x.P.lift) (A i)) := by
  obtain ⟨hl,hr⟩ := Pullback.parts (fun i => (p i).u) A h.panel.degree ha
  have v := h.panel.joint (fun i => [(A i).rep])
    ((PermList.empty (fun i => (p i).m)).cons hr)
  have w := v.get (h.panel.topDegree.add h.panel.marks)
    (i := fun _ => ⟨0,Nat.zero_lt_succ _⟩) (Num.const Γ 0)
  exact Word.append (h.panel.joint (fun i => (A i).generators) hl) w

theorem lifted :
    Word Γ (fun i => Pullback.coset (p i).x.permutation ((A i).project (p i).x.P.lift)) :=
  Paired.coset_project (fun i => (p i).x) (fun i => (p i).x.P.lift) A
    (fun i => (p i).x.permutation) (h.image A ha)

variable (B : ∀ i, GeneratorCoset (p i).G)
    (hb : Word Γ (fun i => Pullback.coset (p i).u (B i)))
include hb

theorem input {measure : α → ℕ} (hm : Num Γ measure) :
    Word Γ (fun i => (visibleUpper (measure i) ((T i).frame (A i) (B i))).input) :=
  h.packet A B (h.lifted A ha) (h.lifted B hb) hm

theorem reduced (r : ∀ i, ((T i).request (A i) (B i)).Reply)
    (hr : Word Γ (fun i => ((T i).request (A i) (B i)).encodeReply (r i))) :
    Word Γ (fun i => Pullback.reply (p i).x.permutation ((T i).reduced (A i) (B i) (r i))) := by
  let raw := fun i => (T i).raw (A i) (B i) (r i)
  have hraw : Word Γ (fun i => Pullback.reply (p i).x.permutation (raw i)) :=
    hr.congr fun i => congrArg (Payload.cosetCodec _).option.put
      ((p i).x.enlargement.recover_numbered (r i)).symm
  exact Paired.restored (fun i => (p i).x.enlargement) (fun i => (T i).relations)
    (fun i => (A i).project (p i).x.P.lift) (fun i => (B i).project (p i).x.P.lift)
    raw (h.panel.topDegree.add h.panel.marks) h.relations (h.lifted A ha) (h.lifted B hb) hraw

end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel.Cuts

