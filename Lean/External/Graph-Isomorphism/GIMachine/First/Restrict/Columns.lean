module

public import GIMachine.First.Restrict.Traversal
public import GIMachine.First.Meet.Rows

@[expose] public section

/-!
# Restricting the permutation columns to an orbit

A row image is calculated in the original numbering and located in the
roster by its unique index. The first permutation is copied pointwise.
The generator list retains every entry in its original position.
-/

namespace GI.RAM.First.Restrict

open Formula Tables

def atIndex (xs : List ℕ) (i : ℕ) := field (Codec.nat.list.put xs) (i+1)

def rowImage (t : Packet) (xs : List ℕ) (i j : ℕ) :=
  seek xs.length (atIndex xs) (second t i (atIndex xs j))

def pairBits (t : Packet) (xs : List ℕ) (i : ℕ) :=
  Meet.writeRow t.degree (fun j => first t i j + 1) ++
    Meet.writeRow xs.length (fun j => rowImage t xs i j + 1)

def pairList (t : Packet) (xs : List ℕ) :=
  Codec.nat.put t.body.1.length ++ (List.range t.body.1.length).flatMap (pairBits t xs)

variable {G : Type} [Group G] {d p : ℕ} (R : Faithful.Numbered d p G) (t : Tables.Input G)
    (i : Fin t.rows)

theorem atIndex_eq (j : (listAt R t i).Index) :
    atIndex (roster (t.packet R) i.val) j.val = ((listAt R t i).atRow j).val := by
  rw [roster_eq, atIndex]
  let l := (listAt R t i).points
  change field (Codec.nat.put (l.map Fin.val).length ++ fields (l.map Fin.val)) (j.val+1) =
    (l.get j).val
  rw [field_succ, field_fields _ _ (by rw [List.length_map]; exact j.isLt), List.getElem_map]
  rfl

theorem rowImage_eq (g : Fin R.gens.length) (j : (listAt R t i).Index) :
    rowImage (t.packet R) (roster (t.packet R) i.val) g.val j.val =
      ((listAt R t i).action.toPerm (R.gens.get g) j).val := by
  rw [rowImage, show (roster (t.packet R) i.val).length = (listAt R t i).points.length from
    roster_length R t i, atIndex_eq, second_eq]
  apply seek_unique
  intro u
  rw [atIndex_eq, Fin.val_inj, RightAction.toPerm_apply, RightAction.toPerm_apply,
    ← Roster.equivariant]
  exact (listAt R t i).injective.eq_iff

theorem pairBits_eq (g : Fin R.gens.length) :
    pairBits (t.packet R) (roster (t.packet R) i.val) g.val =
      (Packet.columnCodec p (t.orbit R i).rows).put
        ((R.action.prod (t.orbit R i).action.toPerm) (R.gens.get g)) := by
  rw [pairBits, roster_length]
  apply congrArg₂ List.append
  · apply Meet.writeRow_eq
    exact fun j => congrArg (· + 1) (first_eq R t g j)
  · apply Meet.writeRow_eq
    exact fun j => congrArg (· + 1) (rowImage_eq R t i g j)

theorem pairList_eq :
    pairList (t.packet R) (roster (t.packet R) i.val) = columns ((t.orbit R i).packet R) := by
  rw [pairList, show (t.packet R).body.1.length = R.gens.length by simp [Input.packet]]
  let c := Packet.columnCodec p (t.orbit R i).rows
  let f := R.action.prod (t.orbit R i).action.toPerm
  change _ = Codec.nat.put (R.gens.map f).length ++ (R.gens.map f).flatMap c.put
  rw [List.length_map, List.flatMap_map]
  exact congrArg (List.append _) (Meet.produce_list _ R.gens _ (pairBits_eq R t i))

variable {α : Type} {Γ : Context α} {q : α → Packet} {xs : α → List ℕ} {u v : α → ℕ}

theorem atIndex_num (h : Word Γ (fun a => Codec.nat.list.put (xs a))) (hu : Num Γ u) :
    Num Γ (fun a => atIndex (xs a) (u a)) :=
  h.field (hu.add (Num.const _ 1))

theorem rowImage_num (h : Word Γ (fun a => (q a).encode))
    (hl : Word Γ (fun a => Codec.nat.list.put (xs a))) (hu : Num Γ u) (hv : Num Γ v) :
    Num Γ (fun a => rowImage (q a) (xs a) (u a) (v a)) :=
  seek_num (f := fun a => atIndex (xs a)) (count_num hl)
    (atIndex_num hl.lift (Num.index Γ)) (second_num h hu (atIndex_num hl hv))

theorem pairList_word (h : Word Γ (fun a => (q a).encode))
    (hl : Word Γ (fun a => Codec.nat.list.put (xs a))) :
    Word Γ (fun a => pairList (q a) (xs a)) := by
  have left := first_num h.lift.lift (Num.index Γ).lift (Num.index Γ.bind)
  have right := rowImage_num h.lift.lift hl.lift.lift (Num.index Γ).lift (Num.index Γ.bind)
  have u := (degree_num h).lift
  have v := (count_num hl).lift
  have firstCol := u.put.append (Word.tabulate' u (left.add (Num.const _ 1)).put)
  have secondCol := v.put.append (Word.tabulate' v (right.add (Num.const _ 1)).put)
  exact (gens_num h).put.append (Word.tabulate' (gens_num h) (firstCol.append secondCol))

end GI.RAM.First.Restrict
