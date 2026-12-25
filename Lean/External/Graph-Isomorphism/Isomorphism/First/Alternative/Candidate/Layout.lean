module

public import Isomorphism.First.Alternative.Direct.Entry
public import GIMachine.Driver.Raw

@[expose] public section

/-!
# Candidate register layout

The saved word starts with the parent degree in unary. One temporary
bit signals that a proposal is pending. These two registers are the
first vacant registers above the caller's private range. The driver
reuses them for packing and unpacking between intervals.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate

open GI.RAM GI.RAM.Driver GI.Graph.FirstPlans.Alternative.Direct

def buffer (k : ℕ) : Buffer registers where
  saved := 29+k
  temp := 30+k
  saved_temp := by omega
  saved_stack := by change 29+k ≠ 28; omega
  saved_mode := by change 29+k ≠ 27; omega
  saved_slot := by change 29+k ≠ 0; omega
  temp_stack := by change 30+k ≠ 28; omega
  temp_mode := by change 30+k ≠ 27; omega
  temp_slot := by change 30+k ≠ 0; omega

/-- All values of the reserve k admit a prepared state with arbitrary
caller storage, pending stack suffix, and random-access memory. -/
def exampleState (k d : ℕ) (word tail : Bits) (privateWords : ℕ → Bits) (mem : Bits → Bool) :
    State :=
  ⟨fun i => if i = 0 then word else if i = 26 then Codec.nat.put d else if i = 28 then tail
    else if 29 ≤ i ∧ i < 29+k then privateWords i else [], mem⟩

theorem prepared (k d : ℕ) (word tail : Bits) (privateWords : ℕ → Bits) (mem : Bits → Bool) :
    let s := exampleState k d word tail privateWords mem
    (inner k).prepared d s ∧ s.reg 0 = word ∧ s.reg 28 = tail ∧ s.mem = mem ∧
      ∀ i, 29 ≤ i → i < 29+k → s.reg i = privateWords i := by
  simp [exampleState, Interface.prepared, Direct.inner]
  constructor
  · intro i hi
    split_ifs <;> first | rfl | omega
  · intro i hi hj
    split_ifs <;> first | rfl | omega

def saved (n : ℕ) (rest : Bits) := Codec.nat.put n ++ rest

def staged (k : ℕ) (s : State) (tail request data : Bits) :=
  (registers.state s request tail).set (buffer k).saved data

def pending (k : ℕ) (s : State) (tail request data : Bits) :=
  (staged k s tail request data).set (buffer k).temp [true]

variable {d k : ℕ} (s : State) (hs : (inner k).prepared d s) (tail word data : Bits)

include hs

theorem clean : (buffer k).clean s :=
  ⟨hs.1.2 _ (.inr (by change 26+(3+k) ≤ 29+k; omega)),
    hs.1.2 _ (.inr (by change 26+(3+k) ≤ 30+k; omega))⟩

theorem staged_temp : (staged k s tail word data).reg (buffer k).temp = [] := by
  simp only [staged, Registers.state, State.set_other _ (buffer k).saved_temp.symm,
    State.set_other _ (buffer k).temp_stack, State.set_other _ (buffer k).temp_slot,
    (clean s hs).2]

theorem staged_scratch (i : ℕ) (hi : (1 ≤ i ∧ i ≤ 25) ∨ 26 + (5+k) ≤ i) :
    (staged k s tail word data).reg i = [] := by
  change (((s.set 0 word).set 28 tail).set (29+k) data).reg i = []
  rw [State.set_other _ (show i ≠ 29+k by omega), State.set_other _ (show i ≠ 28 by omega),
    State.set_other _ (show i ≠ 0 by omega)]
  exact hs.1.2 i (by omega)

theorem pop_pending :
    RunsTo (.op (.pop (buffer k).temp)) (pending k s tail word data) (staged k s tail word data) 1 := by
  have he := Executes.op (pending k s tail word data) (.pop (buffer k).temp)
  simp only [pending, Op.apply, Op.cost, State.set_here, List.tail_cons, State.set_set,
    State.set_eq _ (staged_temp s hs tail word data)] at he
  exact he.within

theorem accept :
    RunsTo (.op (.push registers.mode true)) (staged k s tail word data)
      ((buffer k).child s tail word data) 1 := by
  have he := Executes.op (staged k s tail word data) (.push registers.mode true)
  have hm : s.reg registers.mode = [] := hs.1.1
  simp only [Op.apply, Op.cost, staged, State.set_other _ (buffer k).saved_mode.symm,
    Registers.state_mode, hm, State.swap_set _ (buffer k).saved_mode] at he
  exact he.within

theorem child_stop :
    Test.eval ((buffer k).child s tail word data) (.nonempty (buffer k).temp) = false := by
  simp only [Test.eval, Buffer.child, Registers.start, Registers.flag, Registers.state,
    State.set_other _ (buffer k).saved_temp.symm, State.set_other _ (buffer k).temp_mode,
    State.set_other _ (buffer k).temp_stack, State.set_other _ (buffer k).temp_slot,
    (clean s hs).2]
  rfl

theorem return_stop :
    Test.eval (registers.returned s word tail) (.nonempty (buffer k).temp) = false := by
  simp only [Test.eval, Registers.returned, Registers.flag, Registers.state,
    State.set_other _ (buffer k).temp_mode, State.set_other _ (buffer k).temp_stack,
    State.set_other _ (buffer k).temp_slot, (clean s hs).2]
  rfl

end GI.Graph.FirstPlans.Alternative.Candidate
