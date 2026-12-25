module

public import GIMachine.Window.LogSquared.Decode

@[expose] public section

/-!
# Restoring the original signed window answer

Supply a well-formed dummy pair on failure so that the same parser works
on both branches. Only the original answer's list length selects the tag.
The inverse is taken after multiplying the shift on the left.
-/

namespace GI.Faithful.Window.HJ
open Cited RAM Formula RAM.First Machine.ValueEntry

variable {α : Type} {Γ : Context α} {q : α → Task} {n : α → ℕ}
    {g : ∀ a, Perm (n a)} {gs : ∀ a, List (Perm (n a))}

def pair {n : ℕ} (x : Perm n) (s : List (Perm n)) := Val.list [encPerm x,encGroup s]

theorem decodePair (hn : Num Γ n) (h : Word Γ (fun a => message (pair (g a) (gs a)))) :
    Scan.Table Γ g ∧ Image.PermList Γ gs := by
  have body : Stream Γ (fun a => [encPerm (g a),encGroup (gs a)]) := (unlist h).2
  obtain ⟨first,last⟩ := body.split (width_num hn g)
  refine ⟨decodePerm hn first,decodeGroup hn ?_⟩
  apply Word.congr last
  intro a; rw [Lang.cellsList_cons,Lang.cellsList_nil,List.append_nil]

def chosen (q : Task) (r : q.Reply) : GeneratorCoset (Perm q.n) :=
  r.getD ⟨[],1⟩

def witness (q : Task) (r : q.Reply) : Perm q.n :=
  q.shift⁻¹ * (chosen q r).rep⁻¹

theorem arity (q : Task) (r : q.Reply) :
    field (message (wire q r)) 1 = if r.isSome then 2 else 0 := by
  cases r <;> rfl

theorem responseWord (hq : Word Γ (fun a => (q a).encode)) {r : ∀ a, (q a).Reply}
    (hr : Word Γ (fun a => respond (q a) (r a))) :
    Word Γ (fun a => (q a).respond (r a)) := by
  have p := parse hq
  have raw : Word Γ (fun a => message (wire (q a) (r a))) := Word.unpack hr
  have count := raw.field (Num.const _ 1)
  have x := permValue p.degree (p.shift.inv p.degree)
  have y := groupValue p.degree (Image.PermList.empty _)
  have dummy := (x.cons (y.cons (Values.empty Γ))).wrap.word
  have normalized : Word Γ (fun a => message
      (pair (witness (q a) (r a)) (chosen (q a) (r a)).generators)) := by
    apply (Word.iteEq count (Num.const _ 0) dummy raw).congr
    intro a
    rw [arity]
    cases r a with
    | none => simp [witness,chosen,pair]
    | some z => rfl
  obtain ⟨hw,hg⟩ := decodePair p.degree normalized
  have rep := (p.shift.mul hw p.degree).inv p.degree
  have yes := (Word.bit Γ true).append (Word.append hg rep)
  apply (Word.iteEq count (Num.const _ 0) (Word.bit Γ false) yes).congr
  intro a
  simp only [arity,witness,mul_inv_cancel_left,inv_inv]
  cases r a <;> rfl

end GI.Faithful.Window.HJ
