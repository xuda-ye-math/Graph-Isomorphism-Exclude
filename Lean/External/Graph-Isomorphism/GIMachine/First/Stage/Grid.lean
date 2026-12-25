module

public import GIMachine.First.Stage.Emit

@[expose] public section

/-!
# Two nested row-major loops

The body may issue arbitrary requests through a fixed port. Its caller
saves the context, dimension, both cursors and the accumulator across
each invocation. Only the cell program produces requests.
-/

namespace GI.RAM.First.Stage

open Sweep

variable {Q : Type} {m : ℕ}

structure Solves (deg : ℕ) (P : Q → State → State → Prop) (body : Block)
    (pre : State → Prop) (u : Bits) (v : Fin m → Fin m → Bits)
    (log : Fin m → Fin m → List Q) (cost size : ℕ) : Prop where
  preserve : ∀ {s r}, pre s → r = 0 ∨ 34+deg ≤ r ∧ r ≤ 41+deg →
    ∀ w, pre (s.set r w)
  run : ∀ (i j : Fin m) (s : State), pre s →
    s.reg 0 = Codec.nat.put i.val ++ (Codec.nat.put j.val ++ u) →
    LocalRun P body s (s.set 0 (v i j)) (log i j) cost
  bound : ∀ i j, (v i j).length ≤ size

def entry (deg : ℕ) (body : Block) :=
  Block.seq (.basic (send deg)) (.seq body (.basic (transfer 0 (40+deg))))

def row (deg : ℕ) (body : Block) :=
  Block.seq (.basic (emitSize deg)) (sweep deg (38+deg) (entry deg body))

def grid (deg : ℕ) (body : Block) := sweep deg (36+deg) (row deg body)

def entryFee (m l cost size : ℕ) := 13*l + 26*m + cost + 5*size + 18
def rowFee (m l cost size : ℕ) := 1+(13*m+5)+fee m (entryFee m l cost size)
def gridFee (m l cost size : ℕ) := fee m (rowFee m l cost size)

def rowBits (v : Fin m → Fin m → Bits) (i : Fin m) :=
  Codec.nat.put m ++ (List.finRange m).flatMap (v i)

def gridBits (v : Fin m → Fin m → Bits) := (List.finRange m).flatMap (rowBits v)

def rowLog (log : Fin m → Fin m → List Q) (i : Fin m) := (List.finRange m).flatMap (log i)

def gridLog (log : Fin m → Fin m → List Q) := (List.finRange m).flatMap (rowLog log)

namespace Solves

variable {deg cost size : ℕ} {P : Q → State → State → Prop} {body : Block}
    {pre : State → Prop} {u : Bits} {v : Fin m → Fin m → Bits}
    {log : Fin m → Fin m → List Q}
    (h : Solves deg P body pre u v log cost size)

include h in
theorem entries (s : State) (i : Fin m) (hs : pre s) (h₀ : s.reg 0 = [])
    (hc : s.reg (34+deg) = u) (hi : s.reg (36+deg) = ones i.val)
    (ht : s.reg (41+deg) = []) :
    Body deg (38+deg) P (entry deg body) s (v i) (log i) (entryFee m u.length cost size) := by
  intro j n b
  let t := cursor (38+deg) s j.val n
  let z := buffer deg t b
  have ready : pre z := h.preserve (h.preserve (h.preserve hs (.inr (by omega)) _)
    (.inr (by omega)) _) (.inr (by omega)) _
  have send' := send_run (deg := deg) z u i.val j.val
    (by simp (disch := omega) only [z, buffer, t, cursor, State.set_other, h₀])
    (by simp (disch := omega) only [z, buffer, t, cursor, State.set_other, hc])
    (by simp (disch := omega) only [z, buffer, t, cursor, State.set_other, hi])
    (by simp (disch := omega) only [z, buffer, t, cursor, State.set_other, State.set_here])
    (by simp (disch := omega) only [z, buffer, t, cursor, State.set_other, ht])
  have mid := h.run i j (z.set 0 (Codec.nat.put i.val ++ (Codec.nat.put j.val ++ u)))
    (h.preserve ready (.inl rfl) _) (State.set_here ..)
  rw [State.set_set] at mid
  have output := emit_run deg t b (v i j)
    (by simp (disch := omega) only [t, cursor, State.set_other, h₀])
  have len := h.bound i j
  exact (LocalRun.after send' (mid.before output)).mono (by unfold entryFee; omega)

include h in
theorem rows (s : State) (hs : pre s) (h₀ : s.reg 0 = []) (hc : s.reg (34+deg) = u)
    (hm : s.reg (35+deg) = ones m)
    (hj : s.reg (38+deg) = []) (hr : s.reg (38+deg+1) = []) (ht : s.reg (41+deg) = []) :
    Body deg (36+deg) P (row deg body) s (rowBits v) (rowLog log)
      (rowFee m u.length cost size) := by
  intro i n b
  let t := cursor (36+deg) s i.val n
  have ready : pre t := h.preserve (h.preserve hs (.inr (by omega)) _) (.inr (by omega)) _
  have count : t.reg (35+deg) = ones m :=
    by simp (disch := omega) only [t, cursor, State.set_other, hm]
  have tmp : t.reg (41+deg) = [] :=
    by simp (disch := omega) only [t, cursor, State.set_other, ht]
  have inner := h.entries t i ready
    (by simp (disch := omega) only [t, cursor, State.set_other, h₀])
    (by simp (disch := omega) only [t, cursor, State.set_other, hc])
    (by simp (disch := omega) only [t, cursor, State.set_other, State.set_here]) tmp
  have body' := sweep_run (by omega) (by omega) count
    (by simp (disch := omega) only [t, cursor, State.set_other, hj])
    (by simp (disch := omega) only [t, cursor, State.set_other, hr])
    tmp inner (b ++ Codec.nat.put m)
  rw [List.append_assoc] at body'
  exact LocalRun.after (emitSize_run t b m count tmp) body'

include h in
theorem grid_run (s : State) (b : Bits) (hs : pre s) (h₀ : s.reg 0 = [])
    (hc : s.reg (34+deg) = u) (hm : s.reg (35+deg) = ones m)
    (he : ∀ j, 36+deg ≤ j → j ≤ 41+deg → s.reg j = []) :
    LocalRun P (grid deg body) (buffer deg s b) (buffer deg s (b ++ gridBits v))
      (gridLog log) (gridFee m u.length cost size) := by
  have rows := h.rows s hs h₀ hc hm (he _ (by omega) (by omega))
    (he _ (by omega) (by omega)) (he _ (by omega) (by omega))
  exact sweep_run (by omega) (by omega) hm (he _ (by omega) (by omega))
    (he _ (by omega) (by omega)) (he _ (by omega) (by omega)) rows b

end Solves

end GI.RAM.First.Stage
