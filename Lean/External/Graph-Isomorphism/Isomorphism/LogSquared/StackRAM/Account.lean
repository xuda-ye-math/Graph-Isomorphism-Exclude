module

public import Isomorphism.LogSquared.StackRAM.Iterate

@[expose] public section

/-!
# Charging a depth-first visit

Each node pays for its return. Its parent pays for one descent.
Each external answer that is consumed pays for one step out of
its own frame. A suspended child returns no unused input.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Stack

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

variable {R : Rule} {M n : ℕ} {x y h w s v : Bits} {b : Bool} {l : List Call}

def tagged (e : Call) : Bits × Bits := (e.child :: e.arg,e.reply)
def script (l : List Call) := l.map tagged
def weight (l : List Call) := (l.map Call.cost).sum
def space (M : ℕ) := 4*M + 2
def remains (b : Bool) (v : Bits) := if b then v.length else 0
def target (y s : Bits) (b : Bool) (v : Bits) :=
  if b then finish y v s else stop (true :: v)

def Saved (s : Bits) := s = [] ∨ ∃ a t r, s = save a t r

def Executes (R : Rule) (M : ℕ) (x y : Bits) (log : Script) (n : ℕ) : Prop :=
  x.length ≤ M ∧ ∀ {w b v}, Served log w b v → ∀ s, Saved s →
    ∃ t, Walk R (space M) (live x [] w s) (target y s b v) t ∧
      t + 1 + remains b v ≤ 2*n + w.length

def Ready (R : Rule) (M : ℕ) (e : Call) : Prop :=
  (e.child = true → Executes R M e.arg e.reply e.log e.cost) ∧
  (e.child = false → e.log = [(e.arg,e.reply)] ∧ e.cost = 0)

def Running (R : Rule) (M : ℕ) (x y : Bits) (l : List Call) : Prop :=
  ∀ pre, R x (script (pre ++ l)) y → ∀ {w b v}, Served (l.flatMap Call.log) w b v →
    ∀ s, Saved s → ∃ t, Walk R (space M) (live x (tape (script pre)) w s) (target y s b v) t ∧
      t + remains b v ≤ 2*weight l + 1 + w.length

theorem extend_tape (e : Call) (pre : List Call) :
    tape (script (pre ++ [e])) = tape (script pre) ++ frame e.reply := by
  simp [tape,script,tagged]

theorem issue {pre : List Call} {e : Call}
    (ok : R x (script (pre ++ e :: l)) y) :
    Tick R (live x (tape (script pre)) w s)
      (send x (tape (script pre)) w s (e.child :: e.arg)) := by
  rw [script,List.map_append,List.map_cons] at ok
  exact ⟨_,_,_,_,_,_,_,_,ok,
    Served.paused (script pre) _ _ (script l),rfl,rfl⟩

end GI.LogSquared.Feedback.Stack
end
