module

public import Isomorphism.First.Alternative.Short.Number.Shape
public import Isomorphism.First.Alternative.Short.Read.Map

@[expose] public section

/-!
# Joining an aligned pair of coset lists

Each generator and the distinguished representative are numbered
separately. No matching procedure or equality test on abstract
elements is needed.
-/

namespace GI.RAM.ShortRead

open Formula First GI.Faithful

variable {α : Type} {Γ : Context α} {d : α → ℕ}
    {r : ∀ a, Short (d a)}

theorem Shape.coset (h : Shape Γ r) (c : ∀ a, GeneratorCoset (r a).Source)
    (t : Rows Γ (fun a => Faithful.Packet.rows ((c a).project (r a).first)))
    (l : Rows Γ (fun a => Faithful.Packet.rows ((c a).project (r a).second))) :
    Word Γ (fun a => (Payload.cosetCodec (r a).sourceDegree).put
      ((c a).project (r a).onSource)) := by
  simp only [Faithful.Packet.rows,GeneratorCoset.project,List.map_map,Function.comp_def] at t l
  let xs := fun a => (c a).generators
  let n := fun a => (xs a).length
  have len : Num Γ n := t.count.congr fun _ => List.length_map _
  have base := Rows.mapped (l := xs) (f := fun a g => Faithful.Packet.row ((r a).first g)) t
  have extra := Rows.mapped (l := xs) (f := fun a g => Faithful.Packet.row ((r a).second g)) l
  have letters := (h.liftFin n).pair (z := fun z => (xs z.1).get z.2) base extra
  have data := Atom.Probe.mapTables (l := xs) (n := fun a => (r a).sourceDegree)
    (fun a => (r a).onSource) len letters
  have rep := h.pair (z := fun a => (c a).rep) t.rep l.rep
  exact Word.append data rep

end GI.RAM.ShortRead
