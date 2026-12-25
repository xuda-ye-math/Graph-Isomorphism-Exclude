module

public import GIMachine.Bounded

@[expose] public section

/-!
# Leaving an arbitrary bank of registers untouched

A shift fixes the input register and leaves a gap before the remaining
registers. The map on register names need only be injective. A continuation
can still access the entire register bank, including the saved values.
-/

namespace GI.RAM.First.Restrict.Shift

variable (k : ℕ) (saved : State)

def loc (i : ℕ) := if i = 0 then 0 else k+i

def embed (s : State) : State :=
  ⟨fun i => if i = 0 then s.reg 0 else if i ≤ k then saved.reg i else s.reg (i-k), s.mem⟩

theorem read (s : State) (i : ℕ) : (embed k saved s).reg (loc k i) = s.reg i := by
  by_cases hi : i = 0
  · subst i; rfl
  · simp [embed, loc, hi, show ¬ k+i ≤ k by omega]

theorem write (s : State) (i : ℕ) (w : Bits) :
    embed k saved (s.set i w) = (embed k saved s).set (loc k i) w := by
  simp only [embed, State.set, loc, State.mk.injEq, and_true]
  funext j
  split_ifs <;> first | rfl | omega

def test : Test → Test
  | .empty i => .empty (loc k i)
  | .nonempty i => .nonempty (loc k i)
  | .top i => .top (loc k i)

def op : Op → Op
  | .push i b => .push (loc k i) b
  | .pop i => .pop (loc k i)
  | .load i j => .load (loc k i) (loc k j)
  | .store i j => .store (loc k i) (loc k j)

def code : Program → Program
  | .skip => .skip
  | .op a => .op (op k a)
  | .seq p q => .seq (code p) (code q)
  | .branch b p q => .branch (test k b) (code p) (code q)
  | .loop b p => .loop (test k b) (code p)

theorem check (s : State) (b : Test) : (test k b).eval (embed k saved s) = b.eval s := by
  cases b <;> simp only [test, Test.eval, read]

theorem apply_op (s : State) (a : Op) :
    (op k a).apply (embed k saved s) = embed k saved (a.apply s) := by
  cases a <;> simp only [op, Op.apply, read, write]
  all_goals rfl

theorem cost (s : State) (a : Op) : (op k a).cost (embed k saved s) = a.cost s := by
  cases a <;> simp only [op, Op.cost, read]

def config (tail : List Program) (z : Config) : Config :=
  ⟨z.todo.map (code k) ++ tail, embed k saved z.state⟩

theorem next (p : Program) (rest tail : List Program) (s : State) :
    step (code k p) (rest.map (code k) ++ tail) (embed k saved s) =
      ((step p rest s).1, config k saved tail (step p rest s).2) := by
  cases p <;> simp [code, step, config, check, cost, apply_op]
  all_goals split <;> rfl

theorem halts {z : Config} {n : ℕ} {s : State} (h : Halts z n s)
    {tail : List Program} {m : ℕ} {t : State} (finish : Halts ⟨tail, embed k saved s⟩ m t) :
    Halts (config k saved tail z) (n+m) t := by
  induction h with
  | done s => rw [Nat.zero_add]; exact finish
  | @next p rest s u c n cfg move _ ih =>
    rw [Nat.add_assoc]
    exact .next ((next k saved p rest tail s).trans (by rw [move])) (ih finish)

theorem run {p : Program} {s t : State} {n : ℕ} (h : RunsTo p s t n) :
    RunsTo (code k p) (embed k saved s) (embed k saved t) n := by
  obtain ⟨c, hc, le⟩ := h
  refine ⟨c, ?_, le⟩
  intro tail v m finish
  exact halts k saved hc.halts finish

end GI.RAM.First.Restrict.Shift
