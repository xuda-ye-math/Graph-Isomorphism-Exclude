module

public import GIMachine.First.Sweep.Bounded

@[expose] public section

/-!
# Segments of a loop with queries

A segment executes any number of iterations before an arbitrary
continuation of the same loop. Composition appends both call lists
and adds the two caller costs. This lets a right-recursive dialogue
run on a stack whose first visible entry is the last item.
-/

namespace GI.RAM.First.Listed

open Sweep

variable {Q : Type} {P : Q → State → State → Prop}
  {v : Test} {body : Block} {s t u : State} {n m : ℕ} {l r : List Q}

def Segment (P : Q → State → State → Prop) (v : Test) (body : Block)
    (s t : State) (l : List Q) (n : ℕ) :=
  ∀ {u r m}, LocalRun P (.loop v body) t u r m → LocalRun P (.loop v body) s u (l++r) (n+m)

theorem Segment.nil : Segment P v body s s [] 0 := by
  intro _ _ _ h
  rw [List.nil_append,Nat.zero_add]
  exact h

theorem Segment.mono (h : Segment P v body s t l n) (he : n ≤ m) :
    Segment P v body s t l m :=
  fun hr => (h hr).mono (Nat.add_le_add_right he _)

theorem Segment.step (hv : v.eval s = true) (h : LocalRun P body s t l n) :
    Segment P v body s t l (1+n) :=
  fun hr => LocalRun.step hv h hr

theorem Segment.append (a : Segment P v body s t l n) (b : Segment P v body t u r m) :
    Segment P v body s u (l++r) (n+m) := by
  intro _ _ _ h
  rw [List.append_assoc,Nat.add_assoc]
  exact a (b h)

theorem Segment.finish (h : Segment P v body s t l n) (hv : v.eval t = false) :
    LocalRun P (.loop v body) s t l (n+1) := by
  have f := h (LocalRun.stop hv)
  rwa [List.append_nil] at f

end GI.RAM.First.Listed
