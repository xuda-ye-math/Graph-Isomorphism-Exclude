module

public import GIReduce.Graph.Rooted.Packet
public import GIMachine.Graph.Rooted.Formula.Read

@[expose] public section

/-!
# Reading the two permutation columns of a rooted reply

Each record has two length fields. The initial count and the first
length field precede the first entry. The one-based labels on the
wire are converted back to zero-based images.
-/

namespace GI.Graph.Rooted.Packet

open GI.RAM GI.RAM.Formula

variable {p x : ℕ}

def readFirst (p x : ℕ) (w : Bits) (i j : ℕ) : ℕ :=
  field w ((p+x+2)*i+j+2) - 1

def readSecond (p x : ℕ) (w : Bits) (i j : ℕ) : ℕ :=
  field w ((p+x+2)*i+p+j+3) - 1

theorem readCount_eq (xs : List (PermPair p x)) :
    field ((Payload.pairCodec p x).list.put xs) 0 = xs.length :=
  field_zero _ _

private theorem skip (σ : Equiv.Perm (Fin p)) (tail : Bits) (j : ℕ) :
    field ((Codec.permutation p).put σ ++ tail) (p+1+j) = field tail j := by
  rw [permutation_fields]
  simpa only [tableValues, List.length_cons, List.length_map, List.length_ofFn]
    using field_skip (tableValues σ) tail j

private theorem skip_rows (xs : List (PermPair p x)) (tail : Bits) (j : ℕ) :
    field (xs.flatMap (Payload.pairCodec p x).put ++ tail) ((p+x+2)*xs.length+j) =
      field tail j := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    rw [List.flatMap_cons, List.length_cons, Nat.mul_succ,
      show (p+x+2)*xs.length+(p+x+2)+j =
        p+1+(x+1+((p+x+2)*xs.length+j)) by omega]
    change field ((((Codec.permutation p).put z.1 ++ (Codec.permutation x).put z.2) ++
      xs.flatMap (Payload.pairCodec p x).put) ++ tail) _ = _
    rw [List.append_assoc, List.append_assoc, skip, skip, ih]

private theorem select_row (xs : List (PermPair p x)) (i : Fin xs.length) (j : ℕ) :
    field ((Payload.pairCodec p x).list.put xs) ((p+x+2)*i.val+j+1) =
      field ((Codec.permutation p).put (xs.get i).1 ++
        ((Codec.permutation x).put (xs.get i).2 ++
          (xs.drop (i.val+1)).flatMap (Payload.pairCodec p x).put)) j := by
  have h := congrArg (List.flatMap (Payload.pairCodec p x).put) (List.take_append_drop i.val xs)
  rw [List.drop_eq_getElem_cons i.isLt, List.flatMap_append, List.flatMap_cons] at h
  change field (Codec.nat.put xs.length ++ xs.flatMap (Payload.pairCodec p x).put) _ = _
  have e := skip_rows (xs.take i.val) ((Payload.pairCodec p x).put (xs.get i) ++
    (xs.drop (i.val+1)).flatMap (Payload.pairCodec p x).put) j
  rw [List.length_take_of_le i.isLt.le] at e
  rw [field_succ, ← h]
  apply e.trans
  exact congrArg (fun w => field w j) (List.append_assoc _ _ _)

private theorem perm_value (σ : Equiv.Perm (Fin p)) (j : Fin p) (tail : Bits) :
    field ((Codec.permutation p).put σ ++ tail) (j.val+1) = (σ j).val+1 := by
  obtain ⟨_, h⟩ := readField_perm σ j tail
  rw [permutation_put, List.append_assoc, field_succ, field, h]

theorem readFirst_eq (xs : List (PermPair p x)) (i : Fin xs.length) (j : Fin p) :
    readFirst p x ((Payload.pairCodec p x).list.put xs) i.val j.val = ((xs.get i).1 j).val := by
  rw [readFirst, show (p+x+2)*i.val+j.val+2 = (p+x+2)*i.val+(j.val+1)+1 by omega,
    select_row, perm_value, Nat.add_sub_cancel]

theorem readSecond_eq (xs : List (PermPair p x)) (i : Fin xs.length) (j : Fin x) :
    readSecond p x ((Payload.pairCodec p x).list.put xs) i.val j.val = ((xs.get i).2 j).val := by
  rw [readSecond, show (p+x+2)*i.val+p+j.val+3 =
    (p+x+2)*i.val+(p+1+(j.val+1))+1 by omega,
    select_row, skip, perm_value, Nat.add_sub_cancel]

end GI.Graph.Rooted.Packet
