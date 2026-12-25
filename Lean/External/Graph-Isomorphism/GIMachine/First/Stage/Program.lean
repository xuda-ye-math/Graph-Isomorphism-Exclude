module

public import GIMachine.First.Stage.Frame

@[expose] public section

/-!
# A matrix builder with exact request logs

The only effect beyond replacing the packet in register zero is the
ordered sequence of calls from the supplied cell resolver.
-/

namespace GI.RAM.First.Stage

open Tables Sweep

def program (deg : ℕ) (E : Extract) (body : Block) :=
  Block.seq (.basic (prepare deg E)) (.seq (grid deg body) (.basic (restore deg)))

def work (E : Extract) (l h m cost size b : ℕ) :=
  1 + prepareFee E l h m + (1 + gridFee m l cost size + restoreFee l m b)

variable {Q : Type} {deg p m cost size : ℕ} {P : Q → State → State → Prop} {body : Block}
    {pre : State → Prop} {v : Fin m → Fin m → Bits} {log : Fin m → Fin m → List Q}

theorem program_run (E : Extract) (ps : Columns p m) (tail : Bits) (s : State)
    (h : Solves deg P body pre (Request.header ps ++ tail) v log cost size)
    (hs : high (deg+4) s) (hr : pre s) (h₀ : s.reg 0 = Request.header ps ++ tail) :
    let u := Request.header ps ++ tail
    let b := Request.header ps ++ Codec.nat.put m
    let out := b ++ gridBits v
    LocalRun P (program deg E body) s (s.set 0 out) (gridLog log)
      (work E u.length b.length m cost size out.length) := by
  let u := Request.header ps ++ tail
  let b := Request.header ps ++ Codec.nat.put m
  let t := loaded deg s u m
  have rt : pre t :=
    h.preserve (h.preserve (h.preserve hr (.inr (by omega)) _) (.inl rfl) _) (.inr (by omega)) _
  have clear : ∀ j, 36+deg ≤ j → j ≤ 41+deg → t.reg j = [] := by
    intro j hj _
    simp (disch := omega) only [t, loaded, State.set_other]
    exact hs _ (by omega)
  have loop := h.grid_run t b rt
    (by simp (disch := omega) only [t, loaded, State.set_other, State.set_here])
    (by simp (disch := omega) only [t, loaded, State.set_other, State.set_here, u])
    (State.set_here ..) clear
  exact LocalRun.after (prepare_run deg E ps tail s hs h₀)
    (loop.before (restore_run deg s u (b ++ gridBits v) m hs))

end GI.RAM.First.Stage
