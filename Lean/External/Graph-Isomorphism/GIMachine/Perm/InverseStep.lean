module

public import GIMachine.Perm.Compose
public import GIMachine.Encoding.Compare

@[expose] public section

/-!
# One probe in a preimage search

The candidate index counts down in register 8. A hit transfers its value
to register 9, emptying the counter and ending the search. A miss decrements
the counter. Registers 10 and 11 are temporary comparison operands.
-/

namespace GI.RAM.Inverse

variable {n : Nat} {σ : Equiv.Perm (Fin n)} {y : Fin n} {s : State}

structure Ready (s : State) (σ : Equiv.Perm (Fin n)) (y : Fin n) : Prop where
  table : s.reg 0 = (Codec.permutation n).put σ
  target : s.reg 3 = ones (y.val + 1)
  tmp : s.reg 4 = []
  work : s.reg 5 = []
  spare : s.reg 6 = []
  result : s.reg 9 = []
  first : s.reg 10 = []
  second : s.reg 11 = []

theorem Ready.counter (h : Ready s σ y) (w : Bits) : Ready (s.set 8 w) σ y := by
  rcases h with ⟨a, b, c, d, e, f, g, h⟩
  constructor <;> simp [*]

def prepare : Program :=
  .seq (copy 8 10 4)
    (.seq (access 0 10 5 6) (.seq (.op (.push 11 false)) (copy 3 11 4)))

def prepared (s : State) (σ : Equiv.Perm (Fin n)) (x y : Fin n) :=
  (s.set 10 (ones ((σ x).val + 1))).set 11 (Codec.nat.put (y.val + 1))

theorem prepare_exec (h : Ready s σ y) (x : Fin n) (hc : s.reg 8 = ones (x.val + 1)) :
    RunsTo prepare s (prepared s σ x y) (accessCost n + 26*n + 10) := by
  have cp := copy_exec s (i := 8) (j := 10) (k := 4) (by decide) (by decide) (by decide) h.tmp
  rw [h.first, hc, ones_length, List.append_nil] at cp
  let t := s.set 10 (ones (x.val + 1))
  have look : RunsTo (access 0 10 5 6) t (t.set 10 (ones ((σ x).val + 1))) (accessCost n) :=
    perm_access _ (by decide) (by decide) (by decide) (by decide) σ x
      (by simp [t, h.table]) (State.set_here ..) (by simp [t, h.work]) (by simp [t, h.spare])
  let u := t.set 10 (ones ((σ x).val + 1))
  have push := Executes.op u (.push 11 false)
  have cy := copy_exec ((Op.push 11 false).apply u)
    (i := 3) (j := 11) (k := 4) (by decide) (by decide) (by decide)
    (by simp [Op.apply, u, t, h.tmp])
  have e := cp.within.seq (look.seq (push.within.seq cy.within))
  simp [Op.apply, Op.cost, u, t, h.target, h.second] at e
  exact e.mono (by omega)

def decideHit : Program := onEqual 10 11 (transfer 8 9) (.op (.pop 8))

def step : Program := .seq prepare decideHit

def result (s : State) (x : Fin n) : State := (s.set 8 []).set 9 (ones (x.val + 1))

def stepCost (n : Nat) : Nat := accessCost n + 37*n + 20

theorem step_exec (h : Ready s σ y) (x : Fin n) (hc : s.reg 8 = ones (x.val + 1)) :
    RunsTo step s
      (if σ x = y then result s x else s.set 8 (ones x.val)) (stepCost n) := by
  let t := prepared s σ x y
  let out := if σ x = y then result s x else s.set 8 (ones x.val)
  have clean : (t.set 10 []).set 11 [] = s := by
    simp [t, prepared, State.swap_set _ (show 11 ≠ 10 by decide), s.set_eq h.first, s.set_eq h.second]
  have branch : RunsTo (if (σ x).val + 1 = y.val + 1 then transfer 8 9 else .op (.pop 8))
      ((t.set 10 []).set 11 []) out (5*n+1) := by
    simp only [clean, Nat.add_right_cancel_iff, ← Fin.ext_iff]
    unfold out
    split
    · have e := transfer_exec s (show 8 ≠ 9 by decide) _ hc
      simp only [ones_reverse, ones_length, h.result, List.append_nil] at e
      exact e.within.mono (by omega)
    · have e := Executes.op s (.pop 8)
      simp only [Op.apply, Op.cost, hc, ones_succ, List.tail_cons] at e
      exact e.within.mono (by omega)
  have test := onEqual_exec (show 10 ≠ 11 by decide)
    (show t.reg 10 = ones ((σ x).val + 1) by simp [t, prepared])
    (show t.reg 11 = Codec.nat.put (y.val+1) from State.set_here ..) branch
  exact ((prepare_exec h x hc).seq test).mono (by unfold stepCost; omega)

end GI.RAM.Inverse
