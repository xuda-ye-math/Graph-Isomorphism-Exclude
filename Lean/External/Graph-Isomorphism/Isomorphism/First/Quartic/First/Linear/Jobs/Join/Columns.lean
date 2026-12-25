module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Read
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Lookup
public import Isomorphism.First.Quartic.First.Linear.Jobs.CellOrder

@[expose] public section

/-!
# Projectors, block actions and saved replies in the transmitted order

The only required indices are the positions of the labels in the orbit
list. In particular, the matrix of a projector and a whole row of stored
cosets are both accessible using the same numerical index.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM.Formula GI.Faithful
open Jobs.Transport (Cursor)

namespace Query

variable (q : Query)

abbrev order := labels q.a
abbrev atBlock (i : q.a.labels) := linearRows q.child.frame (q.a.system.cut i)
abbrev action (g : q.child.frame.G) (i : q.a.labels) :=
  label q.a ((q.child.problem.onBlocks q.a.system).act i g)
abbrev value (i k : q.a.labels) :=
  (q.a.cells i k).data.map (GeneratorCoset.project (cover q.child.frame))

end Query

namespace Data

variable {α : Type} {Γ : Context α} {X : α → Query}
    (h : Data Γ X) (i : ∀ a, (X a).a.labels)
    (hi : Num Γ (fun a => label (X a).a (i a)))

include h

theorem count : Num Γ (fun a => Fintype.card (X a).a.labels) :=
  (Cursor.count (c := fun _ => Codec.nat.list.list)
    (fun a => (X a).order) (fun a => (X a).atBlock) h.cuts).congr (fun a => labels_exact (X a).a)

include hi

theorem projector :
    Word Γ (fun a => Codec.nat.list.list.put ((X a).atBlock (i a))) :=
  Cursor.atLabel (c := fun _ => Codec.nat.list.list)
    (fun a => (X a).order) (fun a => (X a).atBlock)
    (fun _ => Cursor.nat.list.list) h.cuts i (fun a => labels_full _ (i a)) hi

theorem cellRow :
    Word Γ (fun a => (Payload.cosetCodec (X a).n).option.list.put
      ((X a).order.map ((X a).value (i a)))) :=
  Cursor.atLabel (c := fun a => (Payload.cosetCodec (X a).n).option.list)
    (fun a => (X a).order) (fun a j => (X a).order.map ((X a).value j))
    (fun a => (Cursor.coset (X a).n).option.list) h.cells i (fun a => labels_full _ (i a)) hi

theorem cell (k : ∀ a, (X a).a.labels) (hk : Num Γ (fun a => label (X a).a (k a))) :
    Word Γ (fun a => vectorReply (X a).child.frame ((X a).a.cells (i a) (k a)).data) :=
  Cursor.atLabel (c := fun a => (Payload.cosetCodec (X a).n).option)
    (fun a => (X a).order) (fun a => (X a).value (i a))
    (fun a => (Cursor.coset (X a).n).option)
    (h.cellRow i hi) k (fun a => labels_full _ (k a)) hk

theorem image (u : ∀ a, Fin (X a).child.frame.gens.length)
    (hu : Num Γ (fun a => (u a).val)) :
    Num Γ (fun a => (X a).action ((X a).child.frame.gens.get (u a)) (i a)) := by
  have row := Cursor.lookup (c := fun _ => Codec.nat.list)
    (fun a => (X a).child.frame.gens) (fun a g => (X a).order.map ((X a).action g))
    (fun _ => Cursor.nat.list) h.actions (i := u) hu
  have w := Cursor.atLabel (c := fun _ => Codec.nat)
    (fun a => (X a).order) (fun a => (X a).action ((X a).child.frame.gens.get (u a)))
    (fun _ => Cursor.nat) row i (fun a => labels_full _ (i a)) hi
  exact (w.append (Word.const Γ [])).headField.congr (fun _ => field_zero _ _)

end Data
end GI.Quartic.Large.Linear.Jobs.Join
