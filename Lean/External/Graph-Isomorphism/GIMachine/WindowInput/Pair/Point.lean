module

public import GIMachine.WindowInput.Pair.Read
public import GIMachine.WindowInput.Entries

@[expose] public section

/-!
# One entry of a product table

The two field lookups run on copies of the grid counters. Multiplication
and the final unary write restore every temporary register.
-/

namespace GI.RAM.WindowInput.Pair

open Window

variable {n : ℕ}

def counters := Program.seq (copy 8 3 5) (copy 2 4 5)

theorem counters_run (s : State) (i j : Fin n) (hi : s.reg 8 = ones (i.val+1))
    (hj : s.reg 2 = ones (j.val+1)) (he : emptyDigits s) :
    RunsTo counters s ((s.set 3 (ones (i.val+1))).set 4 (ones (j.val+1))) (26*n+7) := by
  have hc := (copy_exec s (show 8 ≠ 3 by decide) (show 8 ≠ 5 by decide)
    (by decide) he.2.2.1).seq (copy_exec _ (show 2 ≠ 4 by decide)
    (show 2 ≠ 5 by decide) (by decide) (by simp [he.2.2.1]))
  simp (disch := decide) only [State.set_other,he.1,he.2.1,List.append_nil,hi,hj,ones_length] at hc
  exact hc.within.mono (by omega)

def writePoint := Program.seq joinPoint (prependUnary 3 1)

theorem writePoint_run (s : State) (i j : Fin n) (hd : s.reg 25 = ones n)
    (hi : s.reg 3 = ones (i.val+1)) (hj : s.reg 4 = ones (j.val+1)) (h₅ : s.reg 5 = []) :
    RunsTo writePoint s (((s.set 3 []).set 4 []).set 1
      (Codec.nat.put (j.val+n*i.val+1) ++ s.reg 1)) (36*(n+1)^2) := by
  have he := (joinPoint_run i j s hd hi hj h₅).seq
    (prependUnary_exec _ (show 3 ≠ 1 by decide) (j.val+n*i.val+1) (by simp)).within
  rw [State.swap_set _ (show 4 ≠ 3 by decide),State.set_set,
    State.set_other _ (show 1 ≠ 4 by decide),State.set_other _ (show 1 ≠ 3 by decide)] at he
  refine he.mono ?_
  have hx := Nat.mul_le_mul_left n i.isLt.le
  ring_nf at hx ⊢
  omega

def point (a b : Option ℕ) :=
  Program.seq counters (.seq (readPair a b) writePoint)

variable {s : State} {a b : Option ℕ} {p q : Table n}

theorem point_run (hp : Stored s p a) (hq : Stored s q b) (hd : s.reg 25 = ones n)
    (he : emptyDigits s) (i j : Fin n) (hi : s.reg 8 = ones (i.val+1))
    (hj : s.reg 2 = ones (j.val+1)) :
    RunsTo (point a b) s (s.set 1 (coordinate p q i j ++ s.reg 1)) (128*(n+1)^2) := by
  let t := (s.set 3 (ones (i.val+1))).set 4 (ones (j.val+1))
  have ht : Stored t p a := (hp.set (show 3 ≤ 8 by decide) _).set (by decide) _
  have hu : Stored t q b := (hq.set (show 3 ≤ 8 by decide) _).set (by decide) _
  have hr := readPair_run ht hu i j (by simp [t]) (by simp [t]) he.2.2.1 he.2.2.2
  have hx := (counters_run s i j hi hj he).seq
    (hr.seq (writePoint_run _ (p i) (q j) (by simp [t,hd]) (by simp) (by simp) he.2.2.1))
  simp (disch := decide) only [t,State.set_other,State.swap_set _ (show 4 ≠ 3 by decide),
    State.set_set,State.set_eq _ he.1,State.set_eq _ he.2.1] at hx
  exact hx.mono (by unfold accessCost; nlinarith)

theorem emptyDigits_of_preserved {t : State} (he : emptyDigits s) (ht : preserved s t) :
    emptyDigits t :=
  ⟨(ht 3 (by decide) (by decide)).trans he.1,(ht 4 (by decide) (by decide)).trans he.2.1,
    (ht 5 (by decide) (by decide)).trans he.2.2.1,
    (ht 6 (by decide) (by decide)).trans he.2.2.2⟩

theorem point_cell (hp : Stored s p a) (hq : Stored s q b) (hd : s.reg 25 = ones n)
    (he : emptyDigits s) : Cell s (point a b) (coordinate p q) (128*(n+1)^2) :=
  fun _ ht => point_run (hp.stable ht) (hq.stable ht)
    ((ht 25 (by decide) (by decide)).trans hd) (emptyDigits_of_preserved he ht)

end GI.RAM.WindowInput.Pair
