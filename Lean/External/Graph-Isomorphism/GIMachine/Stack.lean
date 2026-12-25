module

public import GIMachine.Execution

@[expose] public section

/-!
# Stack operations with exact costs

All temporary storage is explicit. The frame lemmas record the effect on
every register and on the random-access memory.
-/

namespace GI.RAM

variable {i j : Nat} {s t : State} {p q : Program} {n : Nat}

@[simp] theorem State.set_id (s : State) (i : Nat) : s.set i (s.reg i) = s := by
  unfold set
  have e : (fun j => if j = i then s.reg i else s.reg j) = s.reg := by
    funext j
    split <;> simp_all
  rw [e]

theorem State.set_eq (s : State) {i : Nat} {u : Bits} (h : s.reg i = u) :
    s.set i u = s := h ▸ s.set_id i

theorem State.swap_set (s : State) {i j : Nat} (h : i ≠ j) (u v : Bits) :
    (s.set i u).set j v = (s.set j v).set i u := by
  simp [set, funext_iff]
  intro k
  split <;> split <;> simp_all

theorem Executes.choose_yes {b : Test} (hb : b.eval s = true) (h : Executes p s t n) :
    Executes (.branch b p q) s t (1 + n) :=
  .branch (by simpa only [hb, ↓reduceIte])

theorem Executes.choose_no {b : Test} (hb : b.eval s = false) (h : Executes q s t n) :
    Executes (.branch b p q) s t (1 + n) :=
  .branch (by simpa only [hb, Bool.false_eq_true, ↓reduceIte])

def clear (i : Nat) : Program := .loop (.nonempty i) (.op (.pop i))

theorem clear_exec (s : State) (i : Nat) (w : Bits) (hi : s.reg i = w) :
    Executes (clear i) s (s.set i []) (2 * w.length + 1) := by
  induction w generalizing s with
  | nil =>
    rw [s.set_eq hi]
    exact .loop_stop (by simp [Test.eval, hi])
  | cons b w ih =>
    have pop : Executes (.op (.pop i)) s (s.set i w) 1 := by
      simpa [Op.apply, Op.cost, hi] using Executes.op s (.pop i)
    have h := Executes.loop_step (b := .nonempty i) (by simp [Test.eval, hi])
      pop (ih _ (State.set_here ..))
    rw [State.set_set] at h
    rw [List.length_cons, show 2 * (w.length + 1) + 1 = 1 + 1 + (2 * w.length + 1) by omega]
    exact h

def pushTop (i j : Nat) : Program :=
  .branch (.top i) (.op (.push j true)) (.op (.push j false))

theorem pushTop_exec {w : Bits} {b : Bool} (hi : s.reg i = b :: w) (j : Nat) :
    Executes (pushTop i j) s (s.set j (b :: s.reg j)) 2 := by
  cases b
  · exact .choose_no (by simp [Test.eval, hi]) (.op s _)
  · exact .choose_yes (by simp [Test.eval, hi]) (.op s _)

def transfer (i j : Nat) : Program :=
  .loop (.nonempty i) (.seq (pushTop i j) (.op (.pop i)))

/-- Transfer the whole source stack onto the destination in reverse order. -/
theorem transfer_exec (s : State) (hij : i ≠ j) (w : Bits) (hi : s.reg i = w) :
    Executes (transfer i j) s ((s.set i []).set j (w.reverse ++ s.reg j))
      (5 * w.length + 1) := by
  induction w generalizing s with
  | nil =>
    rw [s.set_eq hi]
    simp only [List.reverse_nil, List.nil_append, State.set_id]
    exact .loop_stop (by simp [Test.eval, hi])
  | cons b w ih =>
    let t := s.set j (b :: s.reg j)
    have pop : Executes (.op (.pop i)) t (t.set i w) 1 := by
      simpa [Op.apply, Op.cost, t, hij, hi] using Executes.op t (.pop i)
    have h := Executes.loop_step (b := .nonempty i) (by simp [Test.eval, hi])
      ((pushTop_exec hi j).seq pop) (ih _ (State.set_here ..))
    simp only [t, State.set_set, State.set_here,
      State.swap_set _ hij.symm, State.set_set] at h
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [List.length_cons, show 5 * (w.length + 1) + 1 = 1 + (1 + 2 + 1) + (5 * w.length + 1) by omega]
    exact h

end GI.RAM
