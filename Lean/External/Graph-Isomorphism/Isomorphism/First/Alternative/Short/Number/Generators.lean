module

public import Isomorphism.First.Alternative.Short.Number.Lists

@[expose] public section

/-!
# All ambient and denominator letters before compression

An ambient block has the two base lists followed by all swaps involving
its index. A denominator block has only the top relation list.
-/

namespace GI.RAM.ShortRead

open Formula First GI.Faithful First.Image

def ambientRows {d : ℕ} (r : Short d) (i : Fin r.q) :=
  (r.J.cover.generators.map (fun x => r.onSource (Wreath.singleMap (r.J.cover.group × r.B.group) _ i (x,1))) ++
    r.B.gens.map (fun y => r.onSource (Wreath.singleMap (r.J.cover.group × r.B.group) _ i (1,y)))) ++
    (List.finRange r.q).map (fun j => r.onSource (Wreath.blockMap (r.J.cover.group × r.B.group) _ (Equiv.swap i j)))

def relationRows {d : ℕ} (r : Short d) (i : Fin r.q) :=
  r.J.cover.relations.map (fun x => r.onSource (Wreath.singleMap (r.J.cover.group × r.B.group) _ i (x,1)))

theorem ambient_eq {d : ℕ} (r : Short d) :
    (List.finRange r.q).flatMap (ambientRows r) = r.numbered.gens.map r.onSource := by
  simp only [Short.numbered,Wreath.generators,productGenerators,List.map_flatMap,
    List.map_append,List.map_map]
  rfl

theorem relations_eq {d : ℕ} (r : Short d) :
    (List.finRange r.q).flatMap (relationRows r) = r.relations.map r.onSource := by
  simp only [Short.relations,Wreath.kerGenerators,productGenerators,List.map_flatMap,
    List.map_nil,List.append_nil,List.map_map]
  rfl

variable {α : Type} {Γ : Context α} {d : α → ℕ}
    {r : ∀ a, Short (d a)}

theorem ambient (h : Shape Γ r) (t : Packet Γ (fun a => (r a).topQuestion.packet))
    (l : Packet Γ (fun a => (r a).localPacket)) :
    PermList Γ (fun a => (r a).numbered.gens.map (r a).onSource) := by
  let q := fun a => (r a).q
  let b := h.liftFin q
  have x := b.leftLetters (α := Σ a, Fin (q a)) (r := fun z => r z.1)
    (i := Sigma.snd) (l := fun z => (r z.1).J.cover.generators)
    (Num.finIndex Γ q) (t.gens.liftFin q)
  have y := b.rightLetters (α := Σ a, Fin (q a)) (r := fun z => r z.1)
    (i := Sigma.snd) (l := fun z => (r z.1).B.gens)
    (Num.finIndex Γ q) (l.gens.liftFin q)
  have z := b.swaps (α := Σ a, Fin (q a)) (r := fun z => r z.1)
    (i := Sigma.snd) (Num.finIndex Γ q)
  have rows := Atom.Strong.collectFin (m := q) (n := fun a => (r a).sourceDegree)
    (fun a => ambientRows (r a)) h.blocks
    ((x.append y).append z)
  exact Word.congr rows fun a => congrArg (Codec.permutation _).list.put (ambient_eq (r a))

theorem relations (h : Shape Γ r) (t : Packet Γ (fun a => (r a).topQuestion.packet)) :
    PermList Γ (fun a => (r a).relations.map (r a).onSource) := by
  let q := fun a => (r a).q
  have x := (h.liftFin q).leftLetters (α := Σ a, Fin (q a)) (r := fun z => r z.1)
    (i := Sigma.snd) (l := fun z => (r z.1).J.cover.relations)
    (Num.finIndex Γ q) (t.rels.liftFin q)
  have rows := Atom.Strong.collectFin (m := q) (n := fun a => (r a).sourceDegree)
    (fun a => relationRows (r a)) h.blocks x
  exact Word.congr rows fun a => congrArg (Codec.permutation _).list.put (relations_eq (r a))

end GI.RAM.ShortRead
