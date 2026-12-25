module

public import GIMachine.Window.Digits

@[expose] public section

/-!
# Reading two adjacent constructor tags

An option or list uses consecutive unary labels. The common prefix
is removed once before branching. The program is independent of all
input values.
-/

namespace GI.RAM.Window

def dropPrefix : ℕ → Program
  | 0 => .skip
  | k+1 => .seq (.op (.pop 0)) (dropPrefix k)

theorem dropPrefix_run (k : ℕ) (w : Bits) (s : State) (h : s.reg 0 = ones k ++ w) :
    Executes (dropPrefix k) s (s.set 0 w) (2*k+1) := by
  induction k generalizing s with
  | zero =>
    rw [ones_zero,List.nil_append] at h
    rw [State.set_eq _ h]
    exact .skip s
  | succ k ih =>
    rw [ones_succ,List.cons_append] at h
    have he := (Executes.op s (.pop 0)).seq
      (ih _ (by simp [Op.apply,h]))
    rw [Op.apply,State.set_set,Op.cost] at he
    rw [dropPrefix,show 2*(k+1)+1 = 1+1+(2*k+1) by omega]
    exact he

theorem dropCode_stop (k : ℕ) (w : Bits) (s : State)
    (h : s.reg 0 = Codec.nat.put k ++ w) :
    Executes (dropPrefix k) s (s.set 0 (false :: w)) (2*k+1) :=
  dropPrefix_run k _ _ (h.trans (wire_unary _ _))

theorem dropCode_more (k : ℕ) (w : Bits) (s : State)
    (h : s.reg 0 = Codec.nat.put (k+1) ++ w) :
    Executes (dropPrefix k) s (s.set 0 (true :: false :: w)) (2*k+1) := by
  apply dropPrefix_run
  rw [h,wire_unary,ones_add,List.append_assoc]
  rfl

def dropBit := Program.op (.pop 0)

def dropTwo := Program.seq dropBit dropBit

theorem dropBit_run (b : Bool) (w : Bits) (s : State) (h : s.reg 0 = b :: w) :
    Executes dropBit s (s.set 0 w) 1 := by
  simpa only [dropBit,Op.cost,Op.apply,h,List.tail_cons] using Executes.op s (.pop 0)

theorem dropTwo_run (b c : Bool) (w : Bits) (s : State) (h : s.reg 0 = b :: c :: w) :
    Executes dropTwo s (s.set 0 w) 3 := by
  have he := (dropBit_run b _ s h).seq (dropBit_run c w _ (State.set_here ..))
  rwa [State.set_set] at he

end GI.RAM.Window
