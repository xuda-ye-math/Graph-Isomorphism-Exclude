module

public import GIMachine.Gate
public import GIMachine.Copy
public import GIMachine.Encoding.Unary
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# A bounded universal quantifier implemented by a bit loop

The current index is one-based. A failed test replaces the counter by
a single zero bit. An empty register therefore denotes a successful scan.
Both branches restore the scratch register before returning.
-/

namespace GI.RAM.Gate

def fail (i : Nat) : Program := .seq (clear i) (.op (.push i false))

def scan (i : Nat) (g : Gate) : Program :=
  .loop (.top i) (g (.op (.pop i)) (fail i))

def finish (i : Nat) (yes no : Program) :=
  Program.branch (.empty i) yes (.seq (.op (.pop i)) no)

def all (nReg i scratch : Nat) (g : Gate) : Gate :=
  fun yes no => .seq (copy nReg i scratch) (.seq (scan i g) (finish i yes no))

def allCost (n fee : Nat) : Nat := n * (fee + 2*n + 5) + 13*n + 9

variable {s : State} {i n reg scratch fee : Nat} {g : Gate}

def verdict (s : State) (i : Nat) (ok : Bool) : State :=
  s.set i (if ok then [] else [false])

theorem fail_exec (s : State) (i : Nat) (k : Nat) :
    RunsTo (fail i) (s.set i (ones k)) (s.set i [false]) (2*k+3) := by
  have h := (clear_exec (s.set i (ones k)) _ _ (State.set_here ..)).seq
    (Executes.op _ (.push i false))
  simp [Op.apply, Op.cost] at h
  exact h.within.mono (by omega)

def below (P : Fin n → Prop) [DecidablePred P] (m : Nat) :=
  decide (∀ x, x.val < m → P x)

theorem below_last (P : Fin n → Prop) [DecidablePred P] {m : Nat} (hm : m < n) :
    below P (m+1) = (decide (P ⟨m,hm⟩) && below P m) := by
  rw [Bool.eq_iff_iff]
  simp only [below, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨h _ (by simp), fun x hx => h x (by omega)⟩
  · rintro ⟨last, earlier⟩ x hx
    by_cases h : x.val = m
    · rw [show x = ⟨m,hm⟩ from Fin.ext h]
      exact last
    · exact earlier _ (by omega)

theorem scan_exec (P : Fin n → Prop) [DecidablePred P]
    (test : ∀ x : Fin n, Holds g (s.set i (ones (x.val + 1))) (decide (P x)) fee)
    (k : Nat) (hk : k ≤ n) :
    RunsTo (scan i g) (s.set i (ones k)) (verdict s i (below P k))
      (k * (fee + 2*n + 5) + 1) := by
  induction k with
  | zero =>
    have ok : below P 0 = true := by simp [below]
    rw [ok, verdict, Nat.zero_mul]
    exact (Executes.loop_stop (b := .top i) (s := s.set i []) (p := g (.op (.pop i)) (fail i))
      (by simp [Test.eval])).within
  | succ k ih =>
    let x : Fin n := ⟨k, hk⟩
    have step := test x
    have cond : Test.eval (s.set i (ones (k+1))) (.top i) = true := by simp [Test.eval, ones_succ]
    rw [below_last P hk, Nat.succ_mul]
    by_cases hp : P x
    · have pop : RunsTo (if decide (P x) then .op (.pop i) else fail i)
          (s.set i (ones (x.val + 1))) (s.set i (ones k)) 1 := by
        simpa [hp, Op.apply, Op.cost, x, ones_succ] using
          (Executes.op (s.set i (ones (x.val + 1))) (.pop i)).within
      rw [show decide (P ⟨k,hk⟩) = true from decide_eq_true hp, Bool.true_and]
      exact (RunsTo.loop_step cond (step pop) (ih (by omega))).mono (by omega)
    · have bad : RunsTo (if decide (P x) then .op (.pop i) else fail i)
          (s.set i (ones (x.val + 1))) (s.set i [false]) (2*(k+1)+3) := by
        rw [decide_eq_false hp]
        exact fail_exec s i (k+1)
      have stop : Executes (scan i g) (s.set i [false]) (s.set i [false]) 1 :=
        .loop_stop (by simp [Test.eval])
      rw [show decide (P ⟨k,hk⟩) = false from decide_eq_false hp, Bool.false_and]
      exact (RunsTo.loop_step cond (step bad) stop.within).mono (by omega)

theorem finish_exec {yes no : Program} {t : State} {m : Nat} {v : Bool}
    (hi : s.reg i = []) (h : RunsTo (if v then yes else no) s t m) :
    RunsTo (finish i yes no) (verdict s i v) t (3+m) := by
  cases v with
  | false =>
    have pop : Executes (.op (.pop i)) (s.set i [false]) s 1 := by
      simpa [Op.apply, Op.cost, s.set_eq hi] using Executes.op (s.set i [false]) (.pop i)
    exact (RunsTo.choose_no (p := yes) (b := .empty i) (by simp [Test.eval])
      (pop.within.seq (show RunsTo no s t m from h))).mono (by omega)
  | true =>
    simp only [verdict, ↓reduceIte, s.set_eq hi]
    exact (RunsTo.choose_yes (q := .seq (.op (.pop i)) no) (b := .empty i)
      (by simp [Test.eval, hi]) (show RunsTo yes s t m from h)).mono (by omega)

theorem holds_all (P : Fin n → Prop) [DecidablePred P] (hreg : s.reg reg = ones n)
    (hi : s.reg i = []) (hs : s.reg scratch = []) (hri : reg ≠ i) (hrs : reg ≠ scratch)
    (his : i ≠ scratch)
    (test : ∀ x : Fin n, Holds g (s.set i (ones (x.val+1))) (decide (P x)) fee) :
    Holds (all reg i scratch g) s (decide (∀ x, P x)) (allCost n fee) := by
  intro yes no t m h
  have cp := copy_exec s hri hrs his hs
  rw [hi, hreg, List.append_nil, ones_length] at cp
  have loop := scan_exec P test n le_rfl
  have eq : below P n = decide (∀ x, P x) := by simp [below]
  rw [eq] at loop
  exact (cp.within.seq (loop.seq (finish_exec hi h))).mono (by unfold allCost; omega)

end GI.RAM.Gate
