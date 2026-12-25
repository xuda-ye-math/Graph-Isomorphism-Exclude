module

public import GIMachine.Quartic.Field.Rows

@[expose] public section

/-!
# Access and concatenation of coordinate matrices

Skip rows by counting their unary fields. Entry access never assumes a
fixed bit length, and concatenation retains the original multiplicity and
order of rows and columns.
-/

namespace GI.RAM.Quartic.Coeff

open Formula First.Restrict

section

variable {p : ℕ} {I J : Type} (xs : List I) (cs : List J)

theorem skip_vector (v : J → ZMod p) (tail : Bits) (k : ℕ) :
    afterFields (vector cs v ++ tail) (cs.length + 1 + k) = afterFields tail k := by
  rw [vector_eq, List.append_assoc, Nat.succ_add, after_succ]
  simpa only [List.length_map] using after_unary (cs.map fun j => (v j).val) tail k

theorem suffix_row (f : I → J → ZMod p) (i : Fin xs.length) :
    ∃ tail, afterFields (xs.flatMap fun x => vector cs (f x)) (i.val * (cs.length+1)) =
      vector cs (f (xs.get i)) ++ tail := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨xs.flatMap fun y => vector cs (f y), ?_⟩
      rw [Fin.val_zero, zero_mul, List.flatMap_cons]
      rfl
    | succ j =>
      rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm, List.flatMap_cons, skip_vector]
      exact ih j

end

variable {α : Type} {Γ : Context α} {p : α → ℕ} {I J : α → Type}
    {xs ys : ∀ a, List (I a)} {cs ds : ∀ a, List (J a)}
    {f : ∀ a, I a → J a → ZMod (p a)} {v : ∀ a, J a → ZMod (p a)}

theorem row (hc : Num Γ (fun a => (cs a).length))
    (hw : Word Γ (fun a => matrix (xs a) (cs a) (f a)))
    {i : ∀ a, Fin (xs a).length} (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => vector (cs a) (f a ((xs a).get (i a)))) := by
  have stride := hc.add (Num.const Γ 1)
  have rest := hw.afterFields ((hi.mul stride).add (Num.const Γ 1))
  apply (before_word rest (rest.afterFields stride)).congr
  intro a
  obtain ⟨tail,eq⟩ := suffix_row (xs a) (cs a) (f a) (i a)
  have skip : afterFields (vector (cs a) (f a ((xs a).get (i a))) ++ tail)
      ((cs a).length + 1) = tail := skip_vector _ _ _ 0
  rw [matrix_eq, after_succ, eq, skip, before_append]

theorem entry (hc : Num Γ (fun a => (cs a).length))
    (hw : Word Γ (fun a => matrix (xs a) (cs a) (f a)))
    {i : ∀ a, Fin (xs a).length} {j : ∀ a, Fin (cs a).length}
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Coeff Γ (fun a => f a ((xs a).get (i a)) ((cs a).get (j a))) :=
  get (row hc hw (i := i) hi) (j := j) hj

theorem append_vector (hv : Word Γ (fun a => vector (cs a) (v a)))
    (hw : Word Γ (fun a => vector (ds a) (v a))) :
    Word Γ (fun a => vector (cs a ++ ds a) (v a)) := by
  have l := hv.afterFields (Num.const Γ 1)
  have r := hw.afterFields (Num.const Γ 1)
  apply (((width hv).add (width hw)).put.append (l.append r)).congr
  intro a
  simp only [vector_eq, after_one, List.length_append, List.map_append, fields,
    List.flatMap_append]

theorem append_matrix (hv : Word Γ (fun a => matrix (xs a) (cs a) (f a)))
    (hw : Word Γ (fun a => matrix (ys a) (cs a) (f a))) :
    Word Γ (fun a => matrix (xs a ++ ys a) (cs a) (f a)) := by
  have l := hv.afterFields (Num.const Γ 1)
  have r := hw.afterFields (Num.const Γ 1)
  apply (((rows hv).add (rows hw)).put.append (l.append r)).congr
  intro a
  simp only [matrix_eq, after_one, List.length_append, List.flatMap_append]

theorem append_columns (hc : Num Γ (fun a => (cs a).length))
    (hd : Num Γ (fun a => (ds a).length))
    (hv : Word Γ (fun a => matrix (xs a) (cs a) (f a)))
    (hw : Word Γ (fun a => matrix (xs a) (ds a) (f a))) :
    Word Γ (fun a => matrix (xs a) (cs a ++ ds a) (f a)) := by
  let n := fun a => (xs a).length
  have hi := Num.finIndex Γ n
  apply write_matrix (rows hv)
  exact append_vector
    (row (hc.liftFin n) (hv.liftFin n) (i := Sigma.snd) hi)
    (row (hd.liftFin n) (hw.liftFin n) (i := Sigma.snd) hi)

end GI.RAM.Quartic.Coeff
