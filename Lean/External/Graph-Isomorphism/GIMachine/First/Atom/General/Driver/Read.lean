module

public import GIMachine.First.Atom.General.Driver.Relay

@[expose] public section

/-!
# Decoding both lists of a quotient request

The first two unary fields give the selector parameter and the point
degree. Each permutation in the first list occupies one degree field
and one field per point. Skipping its list header and those fields
reveals the full second list without a separate length prefix.
-/

namespace GI.RAM.First.Atom.General

open Formula Image
open GI.Faithful (Perm)

variable {C : Selector} {α : Type} {Γ : Context α}

theorem request_empty (x : Option (Task C)) : (request x).length = 0 ↔ x = none := by
  cases x with
  | none => exact iff_of_true rfl rfl
  | some j => simp [request,Codec.nat_length]

theorem after_list {n : ℕ} (s : List (Perm n)) (w : Bits) :
    afterFields (Route.packed s ++ w) ((n+1)*field (Route.packed s ++ w) 0+1) = w := by
  change afterFields ((Codec.nat.put s.length ++ s.flatMap (Codec.permutation n).put) ++ w)
    ((n+1)*field ((Codec.nat.put s.length ++ s.flatMap (Codec.permutation n).put) ++ w) 0+1) = w
  rw [List.append_assoc,field_zero,Restrict.after_succ]
  exact Restrict.after_perms s w 0

theorem read (x : α → Task C) (h : Word Γ (fun a => request (some (x a)))) :
    Num Γ (fun a => (x a).q.v.n) ∧
    PermList Γ (fun a => (x a).q.s.map (x a).q.v.act) ∧
    PermList Γ (fun a => (x a).q.t.map (x a).q.v.act) ∧
    Num Γ (fun a => (x a).d) := by
  have hd : Num Γ (fun a => (x a).d) := h.headField.congr (fun _ => field_zero _ _)
  have hn : Num Γ (fun a => (x a).q.v.n) :=
    (h.field (Num.const _ 1)).congr (fun a => by rw [request,field_succ,field_zero])
  have w : Word Γ (fun a => Route.packed ((x a).q.s.map (x a).q.v.act) ++
      Route.packed ((x a).q.t.map (x a).q.v.act)) :=
    (h.afterFields (Num.const _ 2)).congr
      (fun a => by rw [request,Restrict.after_succ,Restrict.after_one])
  have skip := ((hn.add (Num.const _ 1)).mul w.headField).add (Num.const _ 1)
  have ht : PermList Γ (fun a => (x a).q.t.map (x a).q.v.act) :=
    (w.afterFields skip).congr (fun a => after_list ((x a).q.s.map (x a).q.v.act) _)
  exact ⟨hn,(Restrict.before_word w ht).congr (fun _ => Restrict.before_append _ _),ht,hd⟩

end GI.RAM.First.Atom.General
