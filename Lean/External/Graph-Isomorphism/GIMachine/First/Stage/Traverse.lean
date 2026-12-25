module

public import GIMachine.First.Stage.Counter

@[expose] public section

/-!
# Ordered accumulation over a finite index type

Each body emits a word and a list of requests. The cursor visits indices
in increasing order. Both the word and the request log concatenate in
that order, without any reordering or removal of repeated requests.
-/

namespace GI.RAM.First.Stage

open Sweep

variable {deg j m c : ℕ} {Q : Type} {P : Q → State → State → Prop}
    {body : Block} {s : State} {word : Fin m → Bits} {log : Fin m → List Q}

def Body (deg j : ℕ) (P : Q → State → State → Prop) (body : Block) (s : State)
    (word : Fin m → Bits) (log : Fin m → List Q) (c : ℕ) :=
  ∀ (i : Fin m) (n : ℕ) (b : Bits),
    LocalRun P body (buffer deg (cursor j s i.val n) b)
      (buffer deg (cursor j s i.val n) (b ++ word i)) (log i) c

theorem traverse_run (hi : j ≤ 38+deg) (h : Body deg j P body s word log c)
    (is : List (Fin m)) (r : ℕ) (b : Bits)
    (ho : is.map Fin.val = List.range' r is.length) (hx : r+is.length = m) :
    LocalRun P (traverse j body) (buffer deg (cursor j s r is.length) b)
      (buffer deg (cursor j s m 0) (b ++ is.flatMap word))
      (is.flatMap log) ((c+5)*is.length+1) := by
  induction is generalizing r b with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hx
    subst r
    simp only [List.length_nil, List.flatMap_nil, List.append_nil, Nat.mul_zero, Nat.zero_add]
    apply LocalRun.stop
    simp (disch := omega) [Test.eval, buffer, cursor]
  | cons i is ih =>
    rw [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at ho
    obtain ⟨rfl,ho⟩ := ho
    rw [List.length_cons] at hx
    have step := (h i (is.length+1) b).before (bump_run hi s i.val is.length (b ++ word i))
    have rest := ih (i.val+1) (b ++ word i) ho (by omega)
    have test : Test.eval (buffer deg (cursor j s i.val (is.length+1)) b)
        (.nonempty (j+1)) = true := by
      simp (disch := omega) [Test.eval, buffer, cursor, ones_succ]
    have run := LocalRun.step test step rest
    rw [List.append_assoc] at run
    rw [List.flatMap_cons, List.flatMap_cons, List.length_cons, Nat.mul_succ]
    exact run.mono (by omega)

def fee (m c : ℕ) := (c+20)*m+7

theorem sweep_run (lo : 36+deg ≤ j) (hi : j ≤ 38+deg)
    (hn : s.reg (35+deg) = ones m) (hj : s.reg j = []) (hr : s.reg (j+1) = [])
    (ht : s.reg (41+deg) = []) (h : Body deg j P body s word log c) (b : Bits) :
    LocalRun P (sweep deg j body) (buffer deg s b)
      (buffer deg s (b ++ (List.finRange m).flatMap word))
      ((List.finRange m).flatMap log) (fee m c) := by
  have ho : (List.finRange m).map Fin.val = List.range' 0 (List.finRange m).length := by
    apply List.ext_getElem <;> simp
  have r := traverse_run hi h (List.finRange m) 0 b ho (by simp)
  rw [List.length_finRange] at r
  have run := LocalRun.after (start_run lo hi m s b hn hj hr ht)
    (r.before (end_run hi m s _ hj hr))
  exact run.mono (by unfold fee; rw [Nat.add_mul, Nat.add_mul]; omega)

end GI.RAM.First.Stage
