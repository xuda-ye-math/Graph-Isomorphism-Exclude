module

public import GIMachine.First.Image.Extract
public import GITheory.Group.Maps.Derived

@[expose] public section

/-!
# Lists of visible permutations

The counted list gives access to its length and each image field.
Prepending a generator, concatenating lists and applying the previously
verified compressor preserve polynomial computability.
-/

noncomputable section

namespace GI.RAM.First.Image

open Formula
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {xs ys : (a : α) → List (Perm (n a))} {g : (a : α) → Perm (n a)}

def PermList (Γ : Context α) {n : α → ℕ} (xs : (a : α) → List (Perm (n a))) :=
  Word Γ (fun a => (Codec.permutation (n a)).list.put (xs a))

namespace PermList

theorem liftFin (h : PermList Γ xs) (k : α → ℕ) :
    PermList (Γ.bindFin k) (fun z => xs z.1) := Word.liftFin h k

theorem count (h : PermList Γ xs) : Num Γ (fun a => (xs a).length) :=
  (Word.headField h).congr (fun _ => field_zero _ _)

theorem data (h : PermList Γ xs) :
    Word Γ (fun a => (xs a).flatMap (Codec.permutation (n a)).put) :=
  (Word.afterFields h (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)

theorem build (h : Num Γ (fun a => (xs a).length))
    (f : Word Γ (fun a => (xs a).flatMap (Codec.permutation (n a)).put)) :
    PermList Γ xs := h.put.append f

theorem empty (n : α → ℕ) : PermList Γ (fun a => ([] : List (Perm (n a)))) :=
  Word.bit Γ false

theorem cons (h : PermList Γ xs) (hg : Scan.Table Γ g) :
    PermList Γ (fun a => g a :: xs a) :=
  build (h.count.add (Num.const _ 1)) (Word.append hg h.data)

theorem append (h : PermList Γ xs) (hy : PermList Γ ys) :
    PermList Γ (fun a => xs a ++ ys a) :=
  build ((h.count.add hy.count).congr (fun _ => List.length_append.symm))
    ((h.data.append hy.data).congr (fun _ => List.flatMap_append.symm))

theorem compressed (h : PermList Γ xs) (hn : Num Γ n) :
    PermList Γ (fun a => compressGenerators (xs a)) := compressed_word hn h

theorem get (h : PermList Γ xs) (hn : Num Γ n)
    {i : (a : α) → Fin (xs a).length} (hi : Num Γ (fun a => (i a).val)) :
    Scan.Table Γ (fun a => (xs a).get (i a)) := by
  have tail := h.data.afterFields ((hn.add (Num.const _ 1)).mul hi)
  have rest := tail.afterFields (hn.add (Num.const _ 1))
  apply (Restrict.before_word tail rest).congr
  intro a
  let l := xs a
  let j := i a
  let c := (Codec.permutation (n a)).put
  have eq := congrArg (List.flatMap c) (List.take_append_drop j.val l)
  rw [List.flatMap_append, List.drop_eq_getElem_cons j.isLt, List.flatMap_cons] at eq
  have skip := Restrict.after_perms (l.take j.val) (c (l.get j) ++
    (l.drop (j.val+1)).flatMap c) 0
  rw [List.length_take_of_le j.isLt.le, Nat.add_zero, afterFields] at skip
  have read : afterFields (l.flatMap c) ((n a+1)*j.val) =
      c (l.get j) ++ (l.drop (j.val+1)).flatMap c := by
    rw [← eq]
    exact skip
  have next : afterFields (c (l.get j) ++ (l.drop (j.val+1)).flatMap c) (n a+1) =
      (l.drop (j.val+1)).flatMap c := Restrict.after_perm _ _ 0
  change Restrict.before (afterFields (l.flatMap c) ((n a+1)*j.val))
    (afterFields (afterFields (l.flatMap c) ((n a+1)*j.val)) (n a+1)) = c (l.get j)
  rw [read, next, Restrict.before_append]

theorem entries (h : PermList Γ xs) (hn : Num Γ n) :
    Scan.Table (Γ.bindFin fun a => (xs a).length) (fun z => (xs z.1).get z.2) := by
  let k := fun a => (xs a).length
  exact (h.liftFin k).get (hn.liftFin k) (i := Sigma.snd) (Num.finIndex Γ k)

theorem map (h : PermList Γ xs) {f : (a : α) → Perm (n a) → Perm (n a)}
    (hf : Scan.Table (Γ.bindFin fun a => (xs a).length) (fun z => f z.1 ((xs z.1).get z.2))) :
    PermList Γ (fun a => (xs a).map (f a)) := by
  apply build (h.count.congr (fun _ => (List.length_map _).symm))
  apply (Restrict.flatMap_word (l := xs)
    (f := fun a t => (Codec.permutation (n a)).put (f a t)) h.count hf).congr
  intro a
  rw [List.flatMap_map]

end PermList

end GI.RAM.First.Image
