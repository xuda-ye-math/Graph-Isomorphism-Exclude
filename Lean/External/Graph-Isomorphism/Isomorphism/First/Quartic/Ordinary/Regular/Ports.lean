module

public import GIMachine.Quartic.Ordinary.Regular.Select
public import Isomorphism.First.Quartic.Ordinary.Residual.Handler

@[expose] public section

/-!
# A two-bit selector on the physical ordinary channel

The selector and recursive-call stubs act only on register zero. In
particular, the word saved by the structural dialogue may be arbitrary,
and the continuation is run with that word intact.
-/

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.RAM.OrdinaryControl GI.Tasks
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Channel Stores Batch Eval)

variable {k d : ℕ} {X : Type*} {C : Channel X (Context k d)}

def held (v w : Bits) : Stores (Context k d) :=
  fun a => (a.base.set (34+k) w).set 0 v

theorem held_eq (v w : Bits) :
    held (k := k) (d := d) v w = fun a => (slot v a).set (34+k) w := by
  funext a
  exact State.swap_set _ (show 34+k ≠ 0 by omega) _ _

theorem held_clean (hs : C.stop = 35+k) (v w : Bits) : C.Good (held v w) := by
  intro a
  rw [held_eq,hs,State.set_other _ (show 35+k ≠ 34+k by omega)]
  exact slot_free v a _ (by omega)

theorem held_empty (v : Bits) :
    held (k := k) (d := d) v [] = slot v := by
  funext a
  rw [held_eq]
  exact State.set_eq _ (slot_free v a _ le_rfl)

variable {p q : Block} {v w : Bits} {l : List X} {n : ℕ} {out : Stores (Context k d)}
    (hs : C.stop = 35+k)

include hs in
theorem choose_run (b : Bool)
    (h : Eval C (if b then q else p) (held v w) out l n) :
    Eval C (choose p q) (held (b::v) w) out l (3+n) := by
  have g : Eval C discard (held (b::v) w) (held v w) [] 1 :=
    .basic (fun _ => discard_run _ _ _) (held_clean hs _ _)
  rw [show 3+n = 1+(1+1+n) by omega]
  apply Eval.branch (f := b) (fun _ => by simp [Test.eval, held])
  cases b <;> exact g.seq h

include hs in
theorem choose_left (h : Eval C p (held v w) out l n) :
    Eval C (choose p q) (held (false::v) w) out l (3+n) :=
  choose_run hs false h

include hs in
theorem choose_right (h : Eval C q (held v w) out l n) :
    Eval C (choose p q) (held (true::v) w) out l (3+n) :=
  choose_run hs true h

include hs in
theorem tag (b : Bool) (v w : Bits) :
    Eval C (.basic (.op (.push 0 b))) (held v w) (held (b::v) w) [] 1 :=
  .basic (fun _ => tag_run _ _ _) (held_clean hs _ _)

variable (hr : C.saved = 34+k) (x : X) {r : Bits}

include hr in
theorem single (w : Bits) (h : C.request x = slot v) (g : C.reply x = slot r) :
    Eval C .call (held v w) (held r w) [x] 1 := by
  have e := Eval.call (C := C) x w
  change Eval C .call (fun a => (C.request x a).set C.saved w)
    (fun a => (C.reply x a).set C.saved w) [x] 1 at e
  rw [h,g,hr,← held_eq,← held_eq] at e
  exact e

include hs hr in
theorem descend_run (w : Bits) (h : C.request x = slot (true::false::v))
    (g : C.reply x = slot r) :
    Eval C descend (held v w) (held r w) [x] 5 :=
  (tag hs false v w).seq ((tag hs true _ w).seq (single hr x w h g))

include hs hr in
theorem submit_run (w : Bits) (h : C.request x = slot (false::v))
    (g : C.reply x = slot r) :
    Eval C submit (held v w) (held r w) [x] 3 :=
  (tag hs false v w).seq (single hr x w h g)

end GI.Quartic.OrdinaryRAM.Regular

