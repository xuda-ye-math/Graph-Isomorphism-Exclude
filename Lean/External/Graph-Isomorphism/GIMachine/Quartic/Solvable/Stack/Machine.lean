module

public import GIMachine.Quartic.Solvable.Stack.Interface

@[expose] public section

/-!
# Control and termination for two successive calls

Only the first call needs a stack entry. Its answer starts the
second call in tail position. A stack entry accounts for the
second child's entire remaining rank plus one return transition.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Stack

variable {J : Type 1} (D : Spec J)

structure Pending where
  parent : J
  child : J
  resume : J
  link : D.call parent = some (child,resume)

structure Machine where
  current : J
  active : Bool
  stack : List (Pending D)

namespace Machine

def start (x : J) : Machine D := ⟨x,true,[]⟩

def reserve : List (Pending D) → ℕ
  | [] => 0
  | p :: l => D.rank p.resume + 1 + reserve l

/-- The top frame must expect the current output. The next frame
expects the output of the suspended continuation. -/
def linked (limit : ℕ) (target : Bits) : List (Pending D) → Bits → Prop
  | [], b => b = target
  | p :: l, b => b = D.output p.child ∧ D.room p.parent ≤ limit ∧
      linked limit target l (D.output p.resume)

variable {D}

def Valid (m : Machine D) (limit : ℕ) (target : Bits) :=
  D.room m.current ≤ limit ∧ linked D limit target m.stack (D.output m.current)

def cost (m : Machine D) :=
  (if m.active then D.rank m.current else 0) + reserve D m.stack

def step : Machine D → Machine D
  | ⟨x,true,l⟩ =>
    match h : D.call x with
    | none => ⟨x,false,l⟩
    | some (y,z) => ⟨y,true,⟨x,y,z,h⟩ :: l⟩
  | ⟨x,false,[]⟩ => ⟨x,false,[]⟩
  | ⟨_,false,p :: l⟩ => ⟨p.resume,true,l⟩

variable {m : Machine D} {limit : ℕ} {target : Bits}

theorem Valid.step (hm : m.Valid limit target) : m.step.Valid limit target := by
  obtain ⟨x,b,l⟩ := m
  cases b with
  | false =>
    cases l with
    | nil => exact hm
    | cons p l =>
      obtain ⟨_,_,hp,h⟩ := hm
      exact ⟨(D.space _ _ _ p.link).2.trans hp,h⟩
  | true =>
    rw [Machine.step]
    split
    · exact hm
    · rename_i y z e
      refine ⟨(D.space x y z e).1.trans hm.1,rfl,hm.1,?_⟩
      change linked D limit target l (D.output z)
      rw [D.answer x y z e]
      exact hm.2

theorem step_cost (m : Machine D) : m.step.cost ≤ m.cost - 1 := by
  obtain ⟨x,b,l⟩ := m
  cases b with
  | false =>
    cases l with
    | nil => exact le_refl _
    | cons p l => simp [step,cost,reserve]
  | true =>
    rw [step]
    split
    · have := D.positive x
      simp [cost]
      omega
    · rename_i y z e
      have := D.decrease x y z e
      simp [cost,reserve]
      omega

theorem finished (h : m.cost = 0) : m.active = false ∧ m.stack = [] := by
  obtain ⟨x,b,l⟩ := m
  have := D.positive x
  cases b <;> cases l <;> simp [cost,reserve] at h ⊢
  omega

variable (D)

def run (x : J) : ℕ → Machine D
  | 0 => start D x
  | n+1 => (run x n).step

theorem valid_run (x : J) (n : ℕ) :
    (run D x n).Valid (D.room x) (D.output x) := by
  induction n with
  | zero => exact ⟨le_refl _,rfl⟩
  | succ _ ih => exact ih.step

theorem run_cost (x : J) (n : ℕ) :
    (run D x n).cost ≤ D.rank x - n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    exact (step_cost _).trans ((Nat.sub_le_sub_right ih _).trans_eq (Nat.sub_sub _ _ _))

theorem end_run (x : J) :
    let m := run D x (D.rank x)
    m.active = false ∧ m.stack = [] ∧ D.output m.current = D.output x := by
  intro m
  have c : m.cost = 0 := Nat.eq_zero_of_le_zero ((run_cost D x _).trans_eq (Nat.sub_self _))
  obtain ⟨b,l⟩ := finished c
  have h := (valid_run D x (D.rank x)).2
  change linked D (D.room x) (D.output x) m.stack (D.output m.current) at h
  rw [l] at h
  exact ⟨b,l,h⟩

end Machine
end GI.RAM.First.Quartic.Inflation.Solvable.Stack

