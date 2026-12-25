module

public import GIMachine.First.Listed.Packer
public import GIMachine.First.Wreath.Values

@[expose] public section

/-!
# Parsing lifts followed by an aligned matrix

The first pair of permutation columns supplies the two degrees. If
there are no lifts, the same degree fields occur at the start of the
raw block. This permits one parser for both cases.
-/

namespace GI.RAM.First.Listed.Pack

open GI.Faithful GI.Tables Formula Restrict

def degree (w : Bits) := field w 1

def arity (w : Bits) := if field w 0 = 0 then field w 2 else field w (degree w+2)

def matrix (p q : ℕ) (w : Bits) :=
  let shift := afterFields (dropPairs p q w) 2
  let ambient := afterFields shift (p+1)
  let stabilizers := afterFields ambient ((p+1)*field ambient 0+1)
  dropPairs p q stabilizers

def column (p q : ℕ) (w : Bits) (i j : ℕ) :=
  Meet.image (p+q+2) w i (p+1+j) - 1

variable {p q : ℕ} (xs : Columns p q) (v : Blocks.Raw p q)

def query := (Packet.columnCodec p q).list.put xs ++ v.encode

theorem count_eq : field (query xs v) 0 = xs.length := Blocks.Data.list_count _ _ _

theorem perm_degree {n : ℕ} (g : Perm n) (tail : Bits) :
    field ((Codec.permutation n).put g ++ tail) 0 = n := by
  rw [permutation_put,List.append_assoc,field_zero]

theorem degree_eq : degree (query xs v) = p := by
  cases xs with
  | nil =>
    change field (Codec.nat.put 0 ++ v.encode) (0+1) = p
    rw [field_succ,Blocks.Raw.encode,field_zero]
  | cons z xs =>
    change field ((Codec.nat.put (z::xs).length ++
      (((Codec.permutation p).put z.1 ++ (Codec.permutation q).put z.2) ++
        xs.flatMap (Packet.columnCodec p q).put)) ++ v.encode) (0+1) = _
    simp only [List.append_assoc,field_succ,perm_degree]

theorem arity_eq : arity (query xs v) = q := by
  rw [arity,count_eq,degree_eq]
  cases xs with
  | nil =>
    rw [List.length_nil,ite_eq_left rfl]
    change field (Codec.nat.put 0 ++ v.encode) (0+1+1) = q
    rw [field_succ,Blocks.Raw.encode,field_succ,field_zero]
  | cons z xs =>
    rw [ite_eq_right (by simp)]
    change field ((Codec.nat.put (z::xs).length ++
      (((Codec.permutation p).put z.1 ++ (Codec.permutation q).put z.2) ++
        xs.flatMap (Packet.columnCodec p q).put)) ++ v.encode) (p+1+1) = _
    simp only [List.append_assoc,field_succ]
    rw [← Nat.add_zero (p+1),Meet.skip_perm,perm_degree]

theorem matrix_eq : matrix p q (query xs v) = (Packet.matrixCodec p q).put v.cells := by
  have skip (g : Perm p) (tail : Bits) : afterFields ((Codec.permutation p).put g ++ tail)
      (p+1) = tail := after_perm _ _ 0
  simp only [matrix,query,skips_pairs _ _ _ _,Blocks.Raw.encode,after_succ,
    show ∀ w : Bits, afterFields w 0 = w from fun _ => rfl,skip,Blocks.after_list]

theorem column_eq (i : Fin xs.length) (j : Fin q) :
    column p q (query xs v) i.val j.val = ((xs.get i).2 j).val :=
  (congrArg (fun z => z-1) (Blocks.second_image xs v.encode i j)).trans (Nat.add_sub_cancel _ 1)

end GI.RAM.First.Listed.Pack
