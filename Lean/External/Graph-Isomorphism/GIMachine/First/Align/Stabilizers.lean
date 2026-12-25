module

public import GIMachine.First.Align.Coset

@[expose] public section

/-!
# Aligning faithful and child stabilizer coordinates

The lower action is converted to a permutation on roster indices by
a unique preimage lookup. The two generator streams use the same
position throughout, and the original ambient list is kept unchanged.
-/

namespace GI.RAM.First.Align

open Formula Tables

def ambientRow (t : Packet) (i : ℕ) :=
  Meet.writeRow t.degree (fun j => Restrict.first t i j + 1)

def ambient (t : Packet) :=
  Codec.nat.put t.body.1.length ++ (List.range t.body.1.length).flatMap (ambientRow t)

def childImage (n : ℕ) (xs : List ℕ) (v : Bits) (i j : ℕ) :=
  Restrict.seek xs.length (Restrict.atIndex xs) (atGen n v i (Restrict.atIndex xs j))

def column (s n : ℕ) (xs : List ℕ) (u v : Bits) (i : ℕ) :=
  Meet.writeRow s (fun j => atGen s u i j + 1) ++
    Meet.writeRow xs.length (fun j => childImage n xs v i j + 1)

def stabilizers (s n : ℕ) (xs : List ℕ) (u v : Bits) :=
  Codec.nat.put (countAt u) ++ (List.range (countAt u)).flatMap (column s n xs u v)

theorem ambient_eq (t : Packet) :
    ambient t = (Codec.permutation t.degree).list.put (t.body.1.map Prod.fst) := by
  have h (i : Fin t.body.1.length) :
      ambientRow t i.val = (Codec.permutation t.degree).put (t.body.1.get i).1 := by
    apply Meet.writeRow_eq
    exact fun j => congrArg (· + 1) (Graph.Rooted.Packet.readFirst_eq t.body.1 i j)
  change _ = Codec.nat.put (t.body.1.map Prod.fst).length ++
    (t.body.1.map Prod.fst).flatMap (Codec.permutation t.degree).put
  rw [ambient,List.length_map,List.flatMap_map,
    Meet.produce_list _ t.body.1 ((Codec.permutation t.degree).put ∘ Prod.fst) h]
  rfl

variable {α : Type} {Γ : Context α} {t : α → Packet} {s n i j : α → ℕ}
    {xs : α → List ℕ} {u v : α → Bits}

theorem ambient_word (ht : Word Γ (fun a => (t a).encode)) :
    Word Γ (fun a => ambient (t a)) := by
  have count := Restrict.gens_num ht
  have m := Restrict.degree_num ht
  have val := Restrict.first_num ht.lift.lift (Num.index Γ).lift (Num.index Γ.bind)
  exact count.put.append (Word.tabulate' count
    (m.lift.put.append (Word.tabulate' m.lift (val.add (Num.const _ 1)).put)))

theorem childImage_num (hn : Num Γ n) (hx : Word Γ (fun a => Codec.nat.list.put (xs a)))
    (hv : Word Γ v) (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun a => childImage (n a) (xs a) (v a) (i a) (j a)) :=
  Restrict.seek_num (f := fun a => Restrict.atIndex (xs a)) (Restrict.count_num hx)
    (Restrict.atIndex_num hx.lift (Num.index Γ))
    (atGen_num hn hv hi (Restrict.atIndex_num hx hj))

theorem stabilizers_word (hs : Num Γ s) (hn : Num Γ n)
    (hx : Word Γ (fun a => Codec.nat.list.put (xs a))) (hu : Word Γ u) (hv : Word Γ v) :
    Word Γ (fun a => stabilizers (s a) (n a) (xs a) (u a) (v a)) := by
  have count := countAt_num hu
  have q := Restrict.count_num hx
  have row := (Num.index Γ).lift
  have col := Num.index Γ.bind
  have left := atGen_num hs.lift.lift hu.lift.lift row col
  have right := childImage_num hn.lift.lift hx.lift.lift hv.lift.lift row col
  have S := hs.lift.put.append (Word.tabulate' hs.lift (left.add (Num.const _ 1)).put)
  have T := q.lift.put.append (Word.tabulate' q.lift (right.add (Num.const _ 1)).put)
  exact count.put.append (Word.tabulate' count (S.append T))

end GI.RAM.First.Align
