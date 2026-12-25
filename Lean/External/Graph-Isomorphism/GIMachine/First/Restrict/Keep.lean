module

public import GIMachine.First.Restrict.Distinct

@[expose] public section

/-!
# Compiling the ordered distinct list

A comparison pass yields the output count. An identical test then emits
the surviving unary fields in increasing order of original position.
-/

namespace GI.RAM.First.Restrict

open Formula

variable {α : Type} {Γ : Context α} {xs : α → List ℕ}

theorem flatten_fields (l : List (List ℕ)) :
    fields l.flatten = (l.map fields).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatten_cons, List.map_cons, List.flatten_cons, ← ih, fields, List.flatMap_append]
    rfl

theorem distinct_word (h : Word Γ (fun a => Codec.nat.list.put (xs a))) :
    Word Γ (fun a => Codec.nat.list.put (distinct (xs a))) := by
  let n := fun a => (xs a).length
  let β := Σ a, Fin (n a)
  let Δ := Γ.bindFin n
  have val := get_num (xs := fun z : β => xs z.1) (h.liftFin n) (i := Sigma.snd)
    (Num.finIndex Γ n)
  have counts := prior_num (xs := fun z : β => xs z.1) (h.liftFin n) (i := Sigma.snd)
    (Num.finIndex Γ n)
  have size : Num Δ (fun z => (keep (xs z.1) z.2).length) := by
    apply (counts.iteEq (Num.const Δ 0) (Num.const Δ 1) (Num.const Δ 0)).congr
    intro z
    simp only [prior_zero, keep]
    split <;> rfl
  have data : Word Δ (fun z => fields (keep (xs z.1) z.2)) := by
    apply (Word.iteEq counts (Num.const Δ 0) val.put (Word.const Δ [])).congr
    intro z
    simp only [prior_zero, keep]
    split
    · rw [fields_cons, fields_nil, List.append_nil]
    · rfl
  have len := Num.sumFin (count_num h) (f := fun a i => (keep (xs a) i).length) size
  have bits := Word.tabulateFin (count_num h) (f := fun a i => fields (keep (xs a) i)) data
  apply (len.put.append bits).congr
  intro a
  change _ = Codec.nat.put (distinct (xs a)).length ++ fields (distinct (xs a))
  rw [distinct, List.length_flatten, List.map_ofFn, Fin.sum_ofFn, flatten_fields, List.map_ofFn]
  rfl

theorem flatMap_word {β : α → Type} {l : (a : α) → List (β a)} {f : (a : α) → β a → Bits}
    (hn : Num Γ (fun a => (l a).length))
    (hf : Word (Γ.bindFin (fun a => (l a).length)) (fun z => f z.1 ((l z.1).get z.2))) :
    Word Γ (fun a => (l a).flatMap (f a)) := by
  apply (Word.tabulateFin hn (f := fun a i => f a ((l a).get i)) hf).congr
  intro a
  rw [List.flatMap_def]
  exact congrArg List.flatten (List.ofFn_getElem_eq_map (l a) (f a))

theorem map_fields_word {β : α → Type} {l : (a : α) → List (β a)} {f : (a : α) → β a → ℕ}
    (hn : Num Γ (fun a => (l a).length))
    (hf : Num (Γ.bindFin (fun a => (l a).length)) (fun z => f z.1 ((l z.1).get z.2))) :
    Word Γ (fun a => fields ((l a).map (f a))) := by
  apply (flatMap_word (l := l) (f := fun a y => Codec.nat.put (f a y)) hn hf.put).congr
  intro a
  rw [fields, List.flatMap_map]

end GI.RAM.First.Restrict
