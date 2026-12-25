module

public import GIMachine.Driver.Intervals

@[expose] public section

/-!
# Changing the entry code of a local interval trace

An entry guard is charged once at the initial interval. The resume
program for each child return stays unchanged.
-/

namespace GI.RAM.Driver.Intervals

universe u v

variable {Q : Type u} {L : Faithful.Layout Q} {Reply : Q → Type v}
    {R : Registers} {B : Code} {ready : State → Prop} {wire : Wire Reply}
    {x : Q} {f : ∀ y : L.Child x, Reply y.val}
    {p : Query (fun y : L.Child x => Reply y.val) (Reply x)} {e : Entry} {n : ℕ}

theorem prepend (h : Intervals R B ready wire x f p e n)
    {B' : Code} (hr : B'.resume = B.resume) (a : ℕ)
    (start : ∀ s, ready s → s.reg R.mode = [] → ∀ tail t m,
      RunsTo (e.body B) (e.input R s tail) t m →
      RunsTo (e.body B') (e.input R s tail) t (a+m)) :
    Intervals R B' ready wire x f p e (a+n) := by
  induction h generalizing a with
  | @done e z m emit =>
    rw [show a+(e.ticks+m) = e.ticks+(a+m) by omega]
    exact .done fun s hs hm tail => start s hs hm tail _ _ (emit s hs hm tail)
  | charge w _ ih => exact .charge w (ih a start)
  | @ask e y k saved m l emit next ih =>
    have ht := ih 0 (by
      intro s hs hm tail t b he
      simpa only [Entry.body, hr, Nat.zero_add] using he)
    rw [Nat.zero_add] at ht
    rw [show a+(e.ticks+m+l) = e.ticks+(a+m)+l by omega]
    exact .ask (fun s hs hm tail => start s hs hm tail _ _ (emit s hs hm tail)) ht

end GI.RAM.Driver.Intervals
