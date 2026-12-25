module

public import GIMachine.Graph.Rooted.Formula.Vector
public import GIReduce.Table.Encoding

@[expose] public section

/-!
# Locating a variable-length record in an encoded vector

Each parser returns the untouched suffix. This allows the matrix parser to
skip rows or individual cells without assuming a common generator count.
-/

namespace GI.RAM.First.Restrict

open Formula

def before (w tail : Bits) : Bits := (w.reverse.drop tail.length).reverse

theorem before_append (w tail : Bits) : before (w ++ tail) tail = w := by
  rw [before, List.reverse_append, ← show tail.reverse.length = tail.length from List.length_reverse, List.drop_left,
    List.reverse_reverse]

theorem before_word {α : Type} {Γ : Context α} {w tail : α → Bits}
    (hw : Word Γ w) (ht : Word Γ tail) : Word Γ (fun a => before (w a) (tail a)) :=
  hw.reverse.dropReverse ht.length

theorem after_succ (n : ℕ) (tail : Bits) (i : ℕ) :
    afterFields (Codec.nat.put n ++ tail) (i+1) = afterFields tail i := by
  rw [afterFields, marker_put, List.tail_cons]

theorem after_one (n : ℕ) (tail : Bits) : afterFields (Codec.nat.put n ++ tail) 1 = tail :=
  after_succ n tail 0

theorem after_unary (xs : List ℕ) (tail : Bits) (i : ℕ) :
    afterFields (fields xs ++ tail) (xs.length + i) = afterFields tail i := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [fields_cons, List.append_assoc, List.length_cons, Nat.succ_add, after_succ, ih]

theorem after_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (tail : Bits) (i : ℕ) :
    afterFields ((Codec.permutation n).put σ ++ tail) (n+1+i) = afterFields tail i := by
  rw [permutation_fields]
  simpa only [tableValues, List.length_cons, List.length_map, List.length_ofFn]
    using after_unary (tableValues σ) tail i

variable {β : Type} {c : Codec β} {skip : Bits → Bits}

def Skips (c : Codec β) (skip : Bits → Bits) : Prop :=
  ∀ z tail, skip (c.put z ++ tail) = tail

theorem Skips.many (h : Skips c skip) (xs : List β) (tail : Bits) :
    skip^[xs.length] (xs.flatMap c.put ++ tail) = tail := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons,
      List.append_assoc, h a, ih]

def vectorSkip (skip : Bits → Bits) (n : ℕ) (w : Bits) :=
  skip^[n] (afterFields w 1)

theorem Skips.vector (h : Skips c skip) (n : ℕ) :
    Skips (c.vector n) (vectorSkip skip n) := by
  intro z tail
  change vectorSkip skip n ((Codec.nat.put (List.ofFn z).length ++
    (List.ofFn z).flatMap c.put) ++ tail) = tail
  rw [vectorSkip, List.append_assoc, after_one]
  simpa only [List.length_ofFn] using h.many (List.ofFn z) tail

def vectorSuffix (skip : Bits → Bits) (w : Bits) (i : ℕ) :=
  skip^[i] (afterFields w 1)

theorem Skips.suffix (h : Skips c skip) {n : ℕ} (z : Fin n → β) (tail : Bits) (i : Fin n) :
    ∃ rest, vectorSuffix skip ((c.vector n).put z ++ tail) i.val = c.put (z i) ++ rest := by
  let xs := List.ofFn z
  have hi : i.val < xs.length := by simp [xs]
  refine ⟨(xs.drop (i.val+1)).flatMap c.put ++ tail, ?_⟩
  change vectorSuffix skip ((Codec.nat.put xs.length ++ xs.flatMap c.put) ++ tail) _ = _
  have eq := congrArg (List.flatMap c.put) (List.take_append_drop i.val xs)
  rw [List.flatMap_append, List.drop_eq_getElem_cons hi, List.flatMap_cons] at eq
  rw [vectorSuffix, List.append_assoc, after_one, ← eq, List.append_assoc, List.append_assoc,
    show xs[i.val] = z i by simp [xs]]
  have e := h.many (xs.take i.val) (c.put (z i) ++ ((xs.drop (i.val+1)).flatMap c.put ++ tail))
  rw [List.length_take_of_le hi.le] at e
  exact e

theorem Skips.record (h : Skips c skip) {n : ℕ} (z : Fin n → β) (tail : Bits) (i : Fin n) :
    let w := vectorSuffix skip ((c.vector n).put z ++ tail) i.val
    before w (skip w) = c.put (z i) := by
  obtain ⟨rest, e⟩ := h.suffix z tail i
  dsimp only
  rw [e, h (z i), before_append]

end GI.RAM.First.Restrict
