module

public import Isomorphism.First.Alternative.Short.Read.Interface
public import GIMachine.First.Restrict.Read

@[expose] public section

/-!
# Parsing records of fixed unary field count

The bit length of a record can vary with every entry. The number of
unary fields is enough to split off a record or a counted list of
records, even if the next packet has unrelated dimensions.
-/

namespace GI.RAM.ShortRead

open Formula First.Restrict

def Fixed {β : Type} (c : Codec β) (k : ℕ) : Prop :=
  ∀ x tail i, afterFields (c.put x ++ tail) (k+i) = afterFields tail i

namespace Fixed

section

variable {β γ : Type} {c : Codec β} {d : Codec γ} {k l : ℕ}

theorem permutation (s : ℕ) : Fixed (Codec.permutation s) (s+1) := after_perm

theorem pair (hc : Fixed c k) (hd : Fixed d l) : Fixed (c.pair d) (k+l) := by
  intro x tail i
  change afterFields ((c.put x.1 ++ d.put x.2) ++ tail) _ = _
  rw [List.append_assoc, Nat.add_assoc, hc, hd]

theorem many (hc : Fixed c k) (xs : List β) (tail : Bits) (i : ℕ) :
    afterFields (xs.flatMap c.put ++ tail) (k*xs.length+i) = afterFields tail i := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, Nat.mul_succ,
      Nat.add_comm (k*xs.length) k, Nat.add_assoc, hc, ih]

theorem vector (hc : Fixed c k) (n : ℕ) : Fixed (c.vector n) (k*n+1) := by
  intro xs tail i
  change afterFields ((Codec.nat.put (List.ofFn xs).length ++
    (List.ofFn xs).flatMap c.put) ++ tail) _ = _
  rw [List.append_assoc, show k*n+1+i = k*n+i+1 by omega, after_succ]
  simpa only [List.length_ofFn] using hc.many (List.ofFn xs) tail i

theorem entry (hc : Fixed c k) (xs : List β) (i : Fin xs.length) :
    let row := afterFields (xs.flatMap c.put) (k*i.val)
    before row (afterFields row k) = c.put (xs.get i) := by
  dsimp only
  let tail := (xs.drop (i.val+1)).flatMap c.put
  have eq := congrArg (List.flatMap c.put) (List.take_append_drop i.val xs)
  rw [List.flatMap_append, List.drop_eq_getElem_cons i.isLt, List.flatMap_cons] at eq
  have read : afterFields (xs.flatMap c.put) (k*i.val) = c.put (xs.get i) ++ tail := by
    rw [← eq]
    have skip := hc.many (xs.take i.val) (c.put (xs.get i) ++ tail) 0
    rw [List.length_take_of_le i.isLt.le, Nat.add_zero, afterFields] at skip
    exact skip
  have next : afterFields (c.put (xs.get i) ++ tail) k = tail := hc _ _ 0
  rw [read, next, before_append]

end

section

variable {α : Type} {Γ : Context α} {β : α → Type} {k : α → ℕ}
    (c : ∀ a, Codec (β a)) (hc : ∀ a, Fixed (c a) (k a)) (hk : Num Γ k)
    {tail : α → Bits}

include hc hk

theorem one {x : ∀ a, β a} (h : Word Γ (fun a => (c a).put (x a) ++ tail a)) :
    Word Γ (fun a => (c a).put (x a)) ∧ Word Γ tail := by
  have rest : Word Γ tail := (h.afterFields hk).congr (fun a => hc a (x a) (tail a) 0)
  exact ⟨(before_word h rest).congr (fun _ => before_append _ _), rest⟩

theorem counted {xs : ∀ a, List (β a)}
    (h : Word Γ (fun a => (c a).list.put (xs a) ++ tail a)) :
    Word Γ (fun a => (c a).list.put (xs a)) ∧ Word Γ tail := by
  have len : Num Γ (fun a => (xs a).length) := by
    apply h.headField.congr
    intro a
    change field ((Codec.nat.put (xs a).length ++ _) ++ _) 0 = _
    rw [List.append_assoc, field_zero]
  have rest : Word Γ tail := by
    apply (h.afterFields ((hk.mul len).add (Num.const _ 1))).congr
    intro a
    change afterFields ((Codec.nat.put (xs a).length ++ _) ++ _) _ = _
    rw [List.append_assoc, after_succ]
    exact (hc a).many (xs a) (tail a) 0
  exact ⟨(before_word h rest).congr (fun _ => before_append _ _), rest⟩

theorem entries {xs : ∀ a, List (β a)}
    (h : Word Γ (fun a => (c a).list.put (xs a))) :
    Word (Γ.bindFin (fun a => (xs a).length)) (fun z => (c z.1).put ((xs z.1).get z.2)) := by
  let n := fun a => (xs a).length
  have data : Word Γ (fun a => (xs a).flatMap (c a).put) :=
    (h.afterFields (Num.const _ 1)).congr (fun _ => after_one _ _)
  have row := (data.liftFin n).afterFields ((hk.liftFin n).mul (Num.finIndex Γ n))
  exact (before_word row (row.afterFields (hk.liftFin n))).congr
    (fun z => (hc z.1).entry (xs z.1) z.2)

end

end Fixed

end GI.RAM.ShortRead
