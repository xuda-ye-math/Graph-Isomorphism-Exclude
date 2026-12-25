module

public import GIMachine.First.Restrict.Suffix

@[expose] public section

/-!
# Reading a numbered table packet

The column pairs occupy a fixed number of unary fields each. A present
cell is prefixed by the number of generators and ends in a single
representative. A missing cell occupies just its tag.
-/

namespace GI.RAM.First.Restrict

open Formula Tables
open Faithful (Perm Payload)

variable {p x : ℕ}

def dropPairs (p x : ℕ) (w : Bits) := afterFields w ((p+x+2) * field w 0 + 1)

theorem after_pairs (ps : Columns p x) (tail : Bits) :
    afterFields (ps.flatMap (Packet.columnCodec p x).put ++ tail) ((p+x+2)*ps.length) = tail := by
  induction ps with
  | nil => simp [afterFields]
  | cons z ps ih =>
    rw [List.length_cons, Nat.mul_succ,
      show (p+x+2)*ps.length+(p+x+2) = p+1+(x+1+(p+x+2)*ps.length) by omega]
    change afterFields ((((Codec.permutation p).put z.1 ++ (Codec.permutation x).put z.2) ++
      ps.flatMap (Packet.columnCodec p x).put) ++ tail) _ = _
    rw [List.append_assoc, List.append_assoc, after_perm, after_perm, ih]

theorem skips_pairs (p x : ℕ) : Skips (Packet.columnCodec p x).list (dropPairs p x) := by
  intro ps tail
  change dropPairs p x ((Codec.nat.put ps.length ++ ps.flatMap (Packet.columnCodec p x).put)
    ++ tail) = tail
  rw [dropPairs, List.append_assoc, field_zero, after_succ, after_pairs]

def columns (t : Packet) := (Packet.columnCodec t.degree t.rows).list.put t.body.1

def matrix (t : Packet) := (Packet.matrixCodec t.degree t.rows).put t.body.2

theorem body_eq (t : Packet) : afterFields t.encode 2 = columns t ++ matrix t := by
  rw [Packet.encode, after_succ, after_one]
  rfl

theorem matrix_eq (t : Packet) : dropPairs t.degree t.rows (afterFields t.encode 2) = matrix t := by
  rw [body_eq]
  exact skips_pairs _ _ _ _

theorem columns_eq (t : Packet) :
    before (afterFields t.encode 2) (matrix t) = columns t := by
  rw [body_eq, before_append]

theorem after_perms (ps : List (Perm p)) (tail : Bits) (i : ℕ) :
    afterFields (ps.flatMap (Codec.permutation p).put ++ tail) ((p+1)*ps.length+i) =
      afterFields tail i := by
  induction ps with
  | nil => simp
  | cons z ps ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, Nat.mul_succ,
      show (p+1)*ps.length+(p+1)+i = p+1+((p+1)*ps.length+i) by omega, after_perm, ih]

def dropCell (p : ℕ) (w : Bits) :=
  if w.headD false then afterFields w.tail ((p+1)*(field w.tail 0 + 1) + 1) else w.tail

theorem skips_cell (p : ℕ) : Skips (Payload.cosetCodec p).option (dropCell p) := by
  rintro (_ | a) tail
  · rfl
  change dropCell p ((true :: ((Codec.nat.put a.generators.length ++
    a.generators.flatMap (Codec.permutation p).put) ++ (Codec.permutation p).put a.rep)) ++ tail) = tail
  rw [dropCell, List.cons_append, List.headD_cons, ite_eq_left rfl, List.tail_cons,
    List.append_assoc, List.append_assoc, field_zero, after_succ, Nat.mul_succ, after_perms]
  exact after_perm a.rep tail 0

theorem dropCell_length (p : ℕ) (w : Bits) : (dropCell p w).length ≤ w.length := by
  have h : w.tail.length ≤ w.length := by rw [List.length_tail]; omega
  rw [dropCell]
  split
  · exact (afterFields_length _ _).trans h
  · exact h

def cell (p x : ℕ) (w : Bits) (i j : ℕ) :=
  let row := vectorSuffix (vectorSkip (dropCell p) x) w i
  let entry := vectorSuffix (dropCell p) row j
  before entry (dropCell p entry)

theorem cell_eq (t : Packet) (i j : Fin t.rows) :
    cell t.degree t.rows (matrix t) i.val j.val =
      (Payload.cosetCodec t.degree).option.put (t.body.2 i j) := by
  obtain ⟨tail, e⟩ := ((skips_cell t.degree).vector t.rows).suffix t.body.2 [] i
  rw [List.append_nil] at e
  unfold cell matrix Packet.matrixCodec
  rw [e]
  exact (skips_cell t.degree).record _ tail j

end GI.RAM.First.Restrict
