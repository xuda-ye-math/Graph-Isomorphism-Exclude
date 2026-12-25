module

public import GIMachine.First.Wreath.Emit

@[expose] public section

/-!
# Suffixes of an aligned block packet
-/

namespace GI.RAM.First.Blocks

open GI.Tables GI.Faithful Formula

structure View where
  degree : ℕ
  arity : ℕ
  shift : Bits
  matching : Bits
  ambient : Bits
  stabilizers : Bits
  cells : Bits

def inspect (w : Bits) : View :=
  let s := field w 0
  let q := field w 1
  let shift := afterFields w 2
  let matching := afterFields shift (s+1)
  let ambient := afterFields matching (q+1)
  let stabilizers := afterFields ambient ((s+1)*field ambient 0+1)
  let cells := Restrict.dropPairs s q stabilizers
  ⟨s,q,shift,matching,ambient,stabilizers,cells⟩

variable {s q : ℕ}

def Data.view (v : Data s q) : View :=
  let cells := (Packet.matrixCodec s q).put v.cells
  let stabilizers := (Packet.columnCodec s q).list.put v.stabilizers ++ cells
  let ambient := (Codec.permutation s).list.put v.ambient ++ stabilizers
  let matching := (Codec.permutation q).put v.matching ++ ambient
  let shift := (Codec.permutation s).put v.shift ++ matching
  ⟨s,q,shift,matching,ambient,stabilizers,cells⟩

theorem after_list (ps : List (Perm s)) (tail : Bits) :
    afterFields ((Codec.permutation s).list.put ps ++ tail)
      ((s+1)*field ((Codec.permutation s).list.put ps ++ tail) 0 + 1) = tail := by
  change afterFields ((Codec.nat.put ps.length ++ ps.flatMap (Codec.permutation s).put) ++ tail)
    ((s+1)*field ((Codec.nat.put ps.length ++ ps.flatMap (Codec.permutation s).put) ++ tail) 0 + 1) = _
  rw [List.append_assoc,field_zero,Restrict.after_succ]
  exact Restrict.after_perms ps tail 0

theorem inspect_eq (v : Data s q) : inspect v.encode = v.view := by
  have skip {k : ℕ} (p : Perm k) (w : Bits) :
      afterFields ((Codec.permutation k).put p ++ w) (k+1) = w :=
    Restrict.after_perm p w 0
  simp only [inspect,Data.encode,Data.view,field_zero,field_succ,Restrict.after_succ,
    show ∀ w : Bits, afterFields w 0 = w from fun _ => rfl,skip,after_list,
    Restrict.skips_pairs _ _ _ _]

namespace View

def move (v : View) (i : ℕ) := field v.shift (i+1) - 1
def partner (v : View) (i : ℕ) := field v.matching (i+1) - 1
def size (v : View) := field v.ambient 0
def count (v : View) := field v.stabilizers 0
def generator (v : View) (i j : ℕ) :=
  Meet.image (v.degree+1) v.ambient i j - 1
def first (v : View) (i j : ℕ) :=
  Meet.image (v.degree+v.arity+2) v.stabilizers i j - 1
def second (v : View) (i j : ℕ) :=
  Meet.image (v.degree+v.arity+2) v.stabilizers i (v.degree+1+j) - 1
def cell (v : View) (i j : ℕ) :=
  Restrict.cell v.degree v.arity v.cells i j

end View

theorem second_image (xs : Columns s q) (tail : Bits) (i : Fin xs.length) (j : Fin q) :
    Meet.image (s+q+2) ((Packet.columnCodec s q).list.put xs ++ tail) i.val (s+1+j.val) =
      ((xs.get i).2 j).val+1 := by
  change Meet.image (s+q+2) ((Codec.nat.put xs.length ++
    xs.flatMap (Packet.columnCodec s q).put) ++ tail) i.val (s+1+j.val) = _
  rw [List.append_assoc,Meet.image,field_succ]
  induction xs with
  | nil => exact Fin.elim0 i
  | cons z xs ih =>
    rw [List.flatMap_cons,List.append_assoc]
    change field (((Codec.permutation s).put z.1 ++ (Codec.permutation q).put z.2) ++ _) _ = _
    rw [List.append_assoc]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,Nat.mul_zero,Nat.zero_add,Nat.add_assoc,Meet.skip_perm,Meet.value_at]
      rfl
    | succ i =>
      rw [Fin.val_succ,Nat.mul_succ,
        show (s+q+2)*i.val+(s+q+2)+(s+1+j.val)+1 =
          s+1+(q+1+((s+q+2)*i.val+(s+1+j.val)+1)) by omega,Meet.skip_perm,Meet.skip_perm]
      exact ih i

namespace Data

variable (v : Data s q)

theorem move (i : Fin s) : v.view.move i.val = (v.shift i).val :=
  (congrArg (fun x => x - 1) (Meet.value_at v.shift i v.view.matching)).trans
    (Nat.add_sub_cancel _ 1)

theorem partner (i : Fin q) : v.view.partner i.val = (v.matching i).val :=
  (congrArg (fun x => x - 1) (Meet.value_at v.matching i v.view.ambient)).trans
    (Nat.add_sub_cancel _ 1)

theorem list_count {α : Type} (c : Codec α) (xs : List α) (tail : Bits) :
    field (c.list.put xs ++ tail) 0 = xs.length := by
  change field ((Codec.nat.put xs.length ++ xs.flatMap c.put) ++ tail) 0 = _
  rw [List.append_assoc,field_zero]

theorem size : v.view.size = v.ambient.length :=
  list_count _ _ v.view.stabilizers

theorem count : v.view.count = v.stabilizers.length :=
  list_count _ _ v.view.cells

theorem generator (i : Fin v.ambient.length) (j : Fin s) :
    v.view.generator i.val j.val = (v.ambient.get i j).val := by
  have e := Meet.image_eq _ (Codec.permutation s).put id
    (fun σ rest y => Meet.value_at σ y rest) Meet.skip_perm v.ambient v.ambient.length
    v.view.stabilizers i j
  rw [← List.append_assoc] at e
  exact (congrArg (fun x => x - 1) e).trans (Nat.add_sub_cancel _ 1)

theorem first (i : Fin v.stabilizers.length) (j : Fin s) :
    v.view.first i.val j.val = ((v.stabilizers.get i).1 j).val :=
  (congrArg (fun x => x - 1) (Meet.column_image v.stabilizers v.view.cells i j)).trans
    (Nat.add_sub_cancel _ 1)

theorem second (i : Fin v.stabilizers.length) (j : Fin q) :
    v.view.second i.val j.val = ((v.stabilizers.get i).2 j).val :=
  (congrArg (fun x => x - 1) (second_image v.stabilizers v.view.cells i j)).trans
    (Nat.add_sub_cancel _ 1)

theorem cell (i j : Fin q) : v.view.cell i.val j.val = Meet.tag (v.cells i j) :=
  Restrict.cell_eq ⟨s,q,[],v.cells⟩ i j

end Data

end GI.RAM.First.Blocks
