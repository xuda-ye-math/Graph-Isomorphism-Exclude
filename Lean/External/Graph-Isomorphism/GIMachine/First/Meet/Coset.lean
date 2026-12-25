module

public import GIMachine.First.Meet.Rows

@[expose] public section

/-!
# Transforming a coset of a single block

The representative follows all generator rows and is read and written
by the same bounded pass. Optional tags are handled by the caller.
-/

namespace GI.RAM.First.Meet

open GI.Faithful Formula

variable {p n : ℕ}

def rows (a : GeneratorCoset (Perm p)) := a.generators ++ [a.rep]

theorem rows_length (a : GeneratorCoset (Perm p)) :
    (rows a).length = a.generators.length+1 := by simp [rows]

theorem rows_put (a : GeneratorCoset (Perm p)) (tail : Bits) :
    (Payload.cosetCodec p).put a ++ tail =
      Codec.nat.put a.generators.length ++
        ((rows a).flatMap (Codec.permutation p).put ++ tail) := by
  change ((Codec.nat.put a.generators.length ++ a.generators.flatMap (Codec.permutation p).put) ++
    (Codec.permutation p).put a.rep) ++ tail = _
  simp [rows,List.append_assoc]

theorem rows_count (a : GeneratorCoset (Perm p)) (tail : Bits) :
    field ((Payload.cosetCodec p).put a ++ tail) 0 = a.generators.length := by
  rw [rows_put,field_zero]

theorem rows_image (a : GeneratorCoset (Perm p)) (tail : Bits) (i : Fin (rows a).length)
    (j : Fin p) :
    image (p+1) ((Payload.cosetCodec p).put a ++ tail) i.val j.val =
      (((rows a).get i) j).val + 1 := by
  rw [rows_put]
  exact image_eq _ (Codec.permutation p).put id
    (fun σ rest y => value_at σ y rest) skip_perm _ _ _ i j

theorem Linked.all {a : GeneratorCoset (Perm p)} {b : GeneratorCoset (Perm n)}
    (h : Linked a b) : List.Forall₂ Extends (Meet.rows a) (Meet.rows b) := by
  unfold Meet.rows
  have cons : List.Forall₂ Extends [a.rep] [b.rep] := .cons h.representative .nil
  exact List.rel_append h.rows cons

def pad (p : ℕ) (w : Bits) : Bits :=
  Codec.nat.put (field w 0) ++
    (List.range (field w 0+1)).flatMap (fun i => padRow p (image (p+1) w i))

def strip (p : ℕ) (w : Bits) : Bits :=
  Codec.nat.put (field w 0) ++ (List.range (field w 0+1)).flatMap
    (fun i => writeRow p (fun j => image (p+2) w i (j+1) - 1))

theorem pad_eq {a : GeneratorCoset (Perm p)} {b : GeneratorCoset (Perm n)}
    (h : Linked a b) (tail : Bits) :
    pad p ((Payload.cosetCodec p).put a ++ tail) = (Payload.cosetCodec n).put b := by
  have e := rows_put b []
  rw [List.append_nil,List.append_nil] at e
  rw [pad,rows_count,h.rows.length_eq,← rows_length,e]
  apply congrArg (List.append _)
  apply produce_list
  intro i
  have lt : i.val < (rows a).length := i.isLt.trans_eq h.all.length_eq.symm
  exact padRow_eq (h.all.get lt i.isLt) _ (rows_image a tail ⟨i.val,lt⟩)

theorem strip_eq {a : GeneratorCoset (Perm p)} {b : GeneratorCoset (Perm n)}
    (h : Linked a b) (tail : Bits) :
    strip p ((Payload.cosetCodec n).put b ++ tail) = (Payload.cosetCodec p).put a := by
  have e := rows_put a []
  rw [List.append_nil,List.append_nil] at e
  rw [strip,rows_count,← h.rows.length_eq,← rows_length,e]
  apply congrArg (List.append _)
  apply produce_list
  intro i
  have lt : i.val < (rows b).length := i.isLt.trans_eq h.all.length_eq
  have row := h.all.get i.isLt lt
  apply writeRow_eq
  intro j
  let y : Fin n := ⟨j.val+1,by have := row.degree; omega⟩
  rw [show p+2 = n+1 by have := row.degree; omega]
  have read := rows_image b tail ⟨i.val,lt⟩ y
  rw [row.rest y j rfl] at read
  exact (congrArg (fun x => x-1) read).trans (Nat.add_sub_cancel _ 1)

end GI.RAM.First.Meet
