module

public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Ordered child calls and suspended parent frames
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

open Formula Image

universe u

/-- Each occurrence in the child list counts separately. The receipt
of a completed child is its actual output word in the given order. -/
structure Machine (X : Type u) where
  children : X → List X
  input : X → Bits
  answer : X → Bits
  fee : X → ℕ
  pays : ∀ x, (children x).length + ((children x).map fee).sum ≤ fee x

namespace Machine

variable {X : Type u} (M : Machine X)

inductive Visit (r : X) : X → Prop
  | root : Visit r r
  | child {x y : X} : Visit r x → y ∈ M.children x → Visit r y

/-- The suspended frame has consumed exactly the prefix before the
current child. It will resume on the untouched suffix. -/
inductive Trail (r : X) : X → Type u
  | root : Trail r r
  | push {x y : X} (seen todo : List X)
      (cut : M.children x = seen ++ y :: todo) (prev : Trail r x) : Trail r y

structure Frame (r : X) where
  node : X
  seen : List X
  todo : List X
  cut : M.children node = seen ++ todo
  trail : M.Trail r node

variable {M} {r x : X}

theorem Trail.visit (s : M.Trail r x) : M.Visit r x := by
  induction s with
  | root => exact .root
  | push _ _ cut _ ih =>
    exact .child ih (by rw [cut]; simp)

def Trail.resume : M.Trail r x → Option (M.Frame r)
  | .root => none
  | @push _ _ _ a b seen todo cut prev =>
    some ⟨a,seen ++ [b],todo,by rw [cut,List.append_assoc,List.singleton_append],prev⟩

def Frame.enter (s : M.Frame r) : Option (M.Frame r) :=
  match h : s.todo with
  | [] => s.trail.resume
  | y :: rest =>
    some ⟨y,[],M.children y,rfl,.push s.seen rest (s.cut.trans (congrArg _ h)) s.trail⟩

variable (M)

def start (r : X) : Option (M.Frame r) :=
  some ⟨r,[],M.children r,rfl,.root⟩

def advance (s : Option (M.Frame r)) : Option (M.Frame r) := s.bind Frame.enter

end Machine
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

