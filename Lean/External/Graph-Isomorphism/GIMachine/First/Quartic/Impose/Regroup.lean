module

public import GIMachine.First.Quartic.Impose.Pack

@[expose] public section

/-!
# Restoring row delimiters

The execution loop emits one flat stream of compact answers. A single
pass of the expression compiler recovers row boundaries by skipping m
records per row. Their generator lists can have arbitrary lengths.
-/

namespace GI.RAM.First.Quartic.Impose

open Formula Restrict GI.Tables GI.Faithful

structure Sheet where
  p : ℕ
  m : ℕ
  cells : Fin m → Fin m → Cell p

namespace Sheet

variable (x : Sheet)

def row (i : Fin x.m) :=
  (List.finRange x.m).flatMap fun j => (cellCodec x.p).put (x.cells i j)

def flat := (List.finRange x.m).flatMap x.row

def input := Codec.nat.put x.p ++ (Codec.nat.put x.m ++ x.flat)

def output := Stage.gridBits (fun i j => (cellCodec x.p).put (x.cells i j))

theorem skip_row (i : Fin x.m) (tail : Bits) :
    (dropCell x.p)^[x.m] (x.row i ++ tail) = tail := by
  have h := (skips_cell x.p).many ((List.finRange x.m).map (x.cells i)) tail
  rw [List.length_map,List.length_finRange,List.flatMap_map] at h
  exact h

theorem skip_prefix (l : List (Fin x.m)) (tail : Bits) :
    (dropCell x.p)^[x.m * l.length] (l.flatMap x.row ++ tail) = tail := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,Nat.mul_succ,Function.iterate_add_apply,List.flatMap_cons,
      List.append_assoc,skip_row,ih]

theorem next (i : Fin x.m) :
    ∃ t, (dropCell x.p)^[x.m*i.val] x.flat = x.row i ++ t := by
  let l := List.finRange x.m
  have hi : i.val < l.length := by simp [l]
  refine ⟨(l.drop (i.val + 1)).flatMap x.row, ?_⟩
  have e := congrArg (List.flatMap x.row) (List.take_append_drop i.val l)
  rw [List.flatMap_append,List.drop_eq_getElem_cons hi,List.flatMap_cons,
    show l[i.val] = i by simp [l]] at e
  rw [flat,← show _ = (List.finRange x.m).flatMap x.row from e]
  have h := x.skip_prefix (l.take i.val) (x.row i ++ (l.drop (i.val+1)).flatMap x.row)
  rwa [List.length_take_of_le hi.le] at h

def readRow (p m : ℕ) (w : Bits) (i : ℕ) :=
  before (vectorSuffix (dropCell p) w (m*i)) (vectorSuffix (dropCell p) w (m*(i+1)))

theorem readRow_eq (i : Fin x.m) :
    readRow x.p x.m (Codec.nat.put x.m ++ x.flat) i.val = x.row i := by
  obtain ⟨t, ht⟩ := x.next i
  rw [readRow,vectorSuffix,vectorSuffix,after_one,Nat.mul_succ,Nat.add_comm,
    Function.iterate_add_apply,ht,skip_row,before_append]

theorem transform : Labels.Transform input output := by
  intro α Γ e h
  let m := fun a => (e a).m
  let p := fun a => (e a).p
  have both := Labels.readNat (n := p) (x := fun a => Codec.nat.put (m a) ++ (e a).flat) h
  have hp := both.1.liftFin m
  have ht := both.2.liftFin m
  have hm := (Labels.readNat (n := m) (x := fun a => (e a).flat) both.2).1
  have hi := Num.finIndex Γ m
  have row := before_word (skipCells_word hp ht ((hm.liftFin m).mul hi))
    (skipCells_word hp ht ((hm.liftFin m).mul (hi.add (Num.const _ 1))))
  exact range_word hm (f := fun a i => Codec.nat.put (m a) ++ (e a).row i)
    ((hm.liftFin m).put.append (row.congr fun z => readRow_eq (e z.1) z.2))

end Sheet
end GI.RAM.First.Quartic.Impose
