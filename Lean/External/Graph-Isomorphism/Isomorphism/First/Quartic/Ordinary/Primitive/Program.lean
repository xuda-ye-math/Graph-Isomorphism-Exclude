module

public import Isomorphism.First.Quartic.Ordinary.Primitive.Full
public import Isomorphism.First.Quartic.Ordinary.Ports.Primitives

@[expose] public section

/-!
# The three ordinary replay formulas from a traversal

Only the outer option of the terminal routine controls whether a
return pass is needed. An empty inner answer is a completed search.
The quotient request and the positive return use the same traversal
with a prescribed upper endpoint.
-/

namespace GI.Quartic.Large.Linear.Engine

open GI.RAM GI.RAM.Formula GI.Faithful

namespace Primitive

theorem deferred (x : Sample) (e : ℕ) (h : trial x = none) :
    Linear.attempt x.j x.hd e = [false] := by
  have ha : (x.j.tryLinear x.hd e).1 = none :=
    Option.map_eq_none_iff.mpr ((x.t.runLinear_none e).mpr h)
  rw [Linear.attempt,ha]

theorem completed (x : Sample) (e : ℕ) (y : (task x).Reply) (h : trial x = some y) :
    Linear.attempt x.j x.hd e = true :: x.j.encodeReply (x.j.recoverSingle x.hd
      (x.t.finishPairs (x.t.back ((task x).tryTerminal_good h).1).result.data)) := by
  let a := x.t.finishPairs (x.t.back ((task x).tryTerminal_good h).1).result.data
  have hz : (x.t.runLinear x.t.measure e).1 = some a := by
    unfold TopQuestion.runLinear
    split
    · rename_i he
      exact (Option.some_ne_none _ (h.symm.trans he)).elim
    · rename_i z he
      have eq : z = y := Option.some.inj (he.symm.trans h)
      subst z
      rfl
  have ha : (x.j.tryLinear x.hd e).1 = some (x.j.recoverSingle x.hd a) :=
    congrArg (Option.map (x.j.recoverSingle x.hd)) hz
  rw [Linear.attempt,ha]

private theorem received (x : Sample) (h : trial x ≠ none) :
    trial x = some ((trial x).getD none) := by
  cases he : trial x with
  | none => exact (h he).elim
  | some _ => rfl

theorem attempt (W : Traversal) {α : Type} {Γ : Context α} {x : α → Sample}
    (e : ℕ) (hx : Given Γ x) :
    Word Γ (fun i => Linear.attempt (x i).j (x i).hd e) := by
  have last := endpoint W hx
  apply First.Image.cases_word (Terminal.deferred hx last)
  · exact (Word.bit _ false).congr fun i => (deferred (x i.val) e i.property).symm
  · let f := @Subtype.val α (fun i => trial (x i) ≠ none)
    let y := fun i => (trial (x (f i))).getD none
    have he := fun i => received (x (f i)) i.property
    have read : AtReply (Γ.reindex f) (fun i => x (f i)) y := by
      have raw : Word Γ (fun i => (x i).terminal (trial (x i))) := Terminal.quotient hx last
      apply ((raw.reindex f).drop (Num.const _ 1)).congr
      intro i
      exact congrArg (fun z : Option (task (x (f i))).Reply =>
        ((x (f i)).terminal z).drop 1) (he i)
    have ans := backward W (hx.reindex f) y read
      (fun i => (task (x (f i))).tryTerminal_good (he i))
    exact ((Word.bit _ true).append ans).congr fun i =>
      (completed (x (f i)) e (y i) (he i)).symm

end Primitive

theorem primitives (W : Traversal) : Primitives where
  attempt := Primitive.attempt W
  quotient := Primitive.quotient W
  positive := fun {_ _ _} e hx {_} he hF => Primitive.positive W hx he hF e

end GI.Quartic.Large.Linear.Engine
