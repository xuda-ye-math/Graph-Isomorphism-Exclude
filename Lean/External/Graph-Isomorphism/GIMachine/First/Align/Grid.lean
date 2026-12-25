module

public import GIMachine.First.Align.Stabilizers

@[expose] public section

/-!
# Transporting the target columns of the grid

An entry on the target side uses the right action of the representative.
The packet contains its inverse action as a permutation, so the formula
finds a unique preimage before selecting the original cell.
-/

namespace GI.RAM.First.Align

open Formula Tables

def targetIndex (n : ℕ) (xs : List ℕ) (v : Bits) (j : ℕ) :=
  Restrict.seek n (atShift n v) (Restrict.atIndex xs j)

def cellBits (t : Packet) (xs : List ℕ) (v : Bits) (i j : ℕ) :=
  Restrict.cell t.degree t.rows (Restrict.matrix t)
    (Restrict.atIndex xs i) (targetIndex t.rows xs v j)

def gridRow (t : Packet) (xs : List ℕ) (v : Bits) (i : ℕ) :=
  Codec.nat.put xs.length ++ (List.range xs.length).flatMap (cellBits t xs v i)

def grid (t : Packet) (xs : List ℕ) (v : Bits) :=
  Codec.nat.put xs.length ++ (List.range xs.length).flatMap (gridRow t xs v)

def result (t : Packet) (xs : List ℕ) (u v : Bits) :=
  Codec.nat.put t.degree ++ (Codec.nat.put xs.length ++
    (shift t.degree u ++ (ambient t ++
      (stabilizers t.degree t.rows xs u v ++ grid t xs v))))

def combine (t : Packet) (xs : List ℕ) (u v : Bits) :=
  if u.headD false then true :: result t xs u.tail v.tail else [false]

variable {α : Type} {Γ : Context α} {t : α → Packet} {n i j : α → ℕ}
    {xs : α → List ℕ} {u v : α → Bits}

theorem targetIndex_num (hn : Num Γ n) (hx : Word Γ (fun a => Codec.nat.list.put (xs a)))
    (hv : Word Γ v) (hj : Num Γ j) :
    Num Γ (fun a => targetIndex (n a) (xs a) (v a) (j a)) :=
  Restrict.seek_num (f := fun a => atShift (n a) (v a)) hn
    (atShift_num hn.lift hv.lift (Num.index Γ)) (Restrict.atIndex_num hx hj)

theorem cellBits_word (ht : Word Γ (fun a => (t a).encode))
    (hx : Word Γ (fun a => Codec.nat.list.put (xs a))) (hv : Word Γ v)
    (hi : Num Γ i) (hj : Num Γ j) :
    Word Γ (fun a => cellBits (t a) (xs a) (v a) (i a) (j a)) :=
  Restrict.cell_word (Restrict.degree_num ht) (Restrict.rows_num ht) (Restrict.matrix_word ht)
    (Restrict.atIndex_num hx hi) (targetIndex_num (Restrict.rows_num ht) hx hv hj)

theorem grid_word (ht : Word Γ (fun a => (t a).encode))
    (hx : Word Γ (fun a => Codec.nat.list.put (xs a))) (hv : Word Γ v) :
    Word Γ (fun a => grid (t a) (xs a) (v a)) := by
  have q := Restrict.count_num hx
  have v := cellBits_word ht.lift.lift hx.lift.lift hv.lift.lift (Num.index Γ).lift
    (Num.index Γ.bind)
  exact q.put.append (Word.tabulate' q (q.lift.put.append (Word.tabulate' q.lift v)))

theorem result_word (ht : Word Γ (fun a => (t a).encode))
    (hx : Word Γ (fun a => Codec.nat.list.put (xs a))) (hu : Word Γ u) (hv : Word Γ v) :
    Word Γ (fun a => result (t a) (xs a) (u a) (v a)) := by
  have s := Restrict.degree_num ht
  have q := Restrict.count_num hx
  have pairs := stabilizers_word s (Restrict.rows_num ht) hx hu hv
  exact s.put.append (q.put.append ((shift_word s hu).append
    ((ambient_word ht).append (pairs.append (grid_word ht hx hv)))))

theorem combine_word (ht : Word Γ (fun a => (t a).encode))
    (hx : Word Γ (fun a => Codec.nat.list.put (xs a))) (hu : Word Γ u) (hv : Word Γ v) :
    Word Γ (fun a => combine (t a) (xs a) (u a) (v a)) := by
  have a : Word Γ (fun x => (u x).tail) :=
    (hu.drop (Num.const _ 1)).congr (fun _ => List.drop_one)
  have b : Word Γ (fun x => (v x).tail) :=
    (hv.drop (Num.const _ 1)).congr (fun _ => List.drop_one)
  exact hu.iteTop ((Word.bit _ true).append (result_word ht hx a b)) (Word.bit _ false)

end GI.RAM.First.Align
