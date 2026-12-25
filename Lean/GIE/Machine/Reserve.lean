module

public import GIE.Machine.Routine

@[expose] public section

/-! # Leaving any fixed bank of registers undisturbed -/

noncomputable section
namespace GIE.Machine

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels GI.LogSquared.Feedback

namespace Reserve

variable (k : ℕ)

def address (i : ℕ) := if i < 30 then i else i+k

/-- The block never sees the intervening registers. -/
def view (s : State) : State := ⟨s.reg ∘ address k,s.mem⟩

def put (base s : State) : State :=
  ⟨fun j => if j < 30 then s.reg j else if j < 30+k then base.reg j else s.reg (j-k),s.mem⟩

theorem recover (s : State) : put k s (view k s) = s := by
  have r : (put k s (view k s)).reg = s.reg := by
    funext i
    simp only [put,view,Function.comp_apply,address]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  exact congrArg (fun f => State.mk f s.mem) r

theorem get (base s : State) (i : ℕ) : (put k base s).reg (address k i) = s.reg i := by
  simp only [put,address]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem set (base s : State) (i : ℕ) (v : Bits) :
    put k base (s.set i v) = (put k base s).set (address k i) v := by
  suffices (put k base (s.set i v)).reg = ((put k base s).set (address k i) v).reg from
    congrArg (fun f => State.mk f s.mem) this
  funext j
  simp only [put,address,State.set]
  split_ifs <;> first | rfl | omega

def test : Test → Test
  | .empty i => .empty (address k i)
  | .nonempty i => .nonempty (address k i)
  | .top i => .top (address k i)

def op : Op → Op
  | .push i b => .push (address k i) b
  | .pop i => .pop (address k i)
  | .load i j => .load (address k i) (address k j)
  | .store i j => .store (address k i) (address k j)

def program : Program → Program
  | .skip => .skip
  | .op a => .op (op k a)
  | .seq a b => .seq (program a) (program b)
  | .branch c a b => .branch (test k c) (program a) (program b)
  | .loop c a => .loop (test k c) (program a)

variable (base s : State)

theorem eval (c : Test) : (test k c).eval (put k base s) = c.eval s := by
  cases c <;> simp [Test.eval,test,get]

theorem apply (a : Op) : (op k a).apply (put k base s) = put k base (a.apply s) := by
  cases a <;> simp only [op,Op.apply,get,set]
  all_goals rfl

theorem cost (a : Op) : (op k a).cost (put k base s) = a.cost s := by
  cases a <;> simp [op,Op.cost,get]

def config (l : List Program) (z : Config) : Config :=
  ⟨z.todo.map (program k) ++ l,put k base z.state⟩

theorem step_eq (p : Program) (r l : List Program) :
    step (program k p) (r.map (program k) ++ l) (put k base s) =
      ((step p r s).1,config k base l (step p r s).2) := by
  cases p <;> simp [step,config,program,eval,cost,apply]
  all_goals split <;> rfl

end Reserve

end GIE.Machine
