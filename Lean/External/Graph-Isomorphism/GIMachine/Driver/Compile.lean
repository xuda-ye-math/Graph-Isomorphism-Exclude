module

public import GIMachine.Driver.Buffer

@[expose] public section

/-!
# Accounting for continuation storage in an individual interval

A bound on the old word plus the raw execution cost also bounds the
new word. Thus the estimate below covers both unpacking and packing.
-/

namespace GI.RAM.Driver.Buffer

variable {R : Registers} {P : Buffer R} {B : Code} {e : Entry}
    {s t : State} {n U : ℕ} {tail : Bits}

theorem before (hs : P.clean s)
    (h : RunsTo (e.body B) (P.input s tail e) t n) :
    RunsTo (e.body (P.preparedCode B)) (e.input R s tail) t (16*e.bytes + 8 + n) := by
  cases e with
  | start request => exact h.mono (Nat.le_add_left _ _)
  | resume reply saved =>
    exact ((P.unpack hs tail reply saved).within.seq h).mono (by simp only [Entry.bytes]; omega)

theorem return_step (hs : P.clean s) (hU : e.bytes+n ≤ U) {reply : Bits}
    (h : RunsTo (e.body B) (P.input s tail e) (R.returned s reply tail) n) :
    RunsTo (e.body (P.compile B)) (e.input R s tail) (R.returned s reply tail) (n+33*U+19) := by
  rw [body]
  exact ((before hs h).seq (P.done tail reply).within).mono (by omega)

theorem child_step (hs : P.clean s) (hU : e.bytes+n ≤ U) {request saved : Bits}
    (h : RunsTo (e.body B) (P.input s tail e) (P.child s tail request saved) n) :
    RunsTo (e.body (P.compile B)) (e.input R s tail)
      (R.start s request (true :: (frame saved ++ tail))) (n+33*U+19) := by
  have hn := P.growth hs h
  rw [body]
  exact ((before hs h).seq (P.pack hs tail request saved).within).mono (by omega)

end GI.RAM.Driver.Buffer
