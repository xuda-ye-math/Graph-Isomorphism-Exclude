module

public import Isomorphism.First.Quartic.Ordinary.Residual.Trace
public import GIMachine.Quartic.Aligned.Common.Fields
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Reading the available prefix of a sequence of requests

A completed component leaves a suffix for its successor. An interrupted
component exposes the first request without a supplied reply. Repeated
occurrences are read in order, independently of equality of the requests.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common

abbrev Script := List (Bits × Bits)

inductive Served : Script → Bits → Bool → Bits → Prop
  | endOf (tail : Bits) : Served [] tail true tail
  | ask (q r : Bits) (l : Script) : Served ((q,r) :: l) [] false q
  | read {l : Script} {w v : Bits} {b : Bool} (q r : Bits) (h : Served l w b v) :
      Served ((q,r) :: l) (Driver.frame r ++ w) b v

def report (answer : Bits) (complete : Bool) (remaining : Bits) : Bits :=
  if complete then false :: (Driver.frame answer ++ remaining) else true :: remaining

namespace Served

variable {l r : Script} {w v : Bits} {b : Bool}

theorem split (h : Served (l ++ r) w b v) :
    ∃ c y, Served l w c y ∧
      (c = true → Served r y b v) ∧ (c = false → b = false ∧ y = v) := by
  induction l generalizing w with
  | nil => exact ⟨true,w,.endOf w,fun _ => h,by simp⟩
  | cons p l ih =>
    rcases p with ⟨q,a⟩
    rw [List.cons_append] at h
    cases h with
    | ask => exact ⟨false,v,.ask _ _ _,by simp,fun _ => ⟨rfl,rfl⟩⟩
    | read _ _ g =>
      obtain ⟨c,y,prev,left,right⟩ := ih g
      exact ⟨c,y,.read _ _ prev,left,right⟩

theorem supplied (pre : Script) (tail : Bits) :
    Served pre (tape pre ++ tail) true tail := by
  induction pre with
  | nil => exact .endOf tail
  | cons p l ih =>
    rw [show tape (p::l) = Driver.frame p.2 ++ tape l from rfl,List.append_assoc]
    exact .read _ _ ih

theorem paused (pre : Script) (q r : Bits) (rest : Script) :
    Served (pre ++ (q,r) :: rest) (tape pre) false q := by
  induction pre with
  | nil => exact .ask _ _ _
  | cons p l ih => exact .read _ _ ih

theorem decode {X : Type*} {f : X → Bits × Bits} {xs : List X}
    (h : Served (xs.map f) w b v) :
    ∃ pre rem tail, pre ++ rem = xs ∧ (rem ≠ [] → tail = []) ∧
      w = tape (pre.map f) ++ tail ∧
      ∀ out, report out b v = event (Driver.frame out ++ tail) (rem.map f) := by
  induction xs generalizing w with
  | nil =>
    cases h
    exact ⟨[],[],_,rfl,by simp,rfl,fun _ => rfl⟩
  | cons z xs ih =>
    rw [List.map_cons] at h
    generalize e : f z = a at h
    rcases a with ⟨q,r⟩
    cases h with
    | ask =>
      refine ⟨[],z::xs,[],rfl,fun _ => rfl,rfl,?_⟩
      intro out
      rw [List.map_cons,e]
      rfl
    | read _ _ g =>
      obtain ⟨l,u,t,hl,ht,hw,hr⟩ := ih g
      refine ⟨z::l,u,t,by rw [List.cons_append,hl],ht,?_,hr⟩
      rw [List.map_cons,e,hw,show tape ((q,r)::l.map f) = Driver.frame r ++ tape (l.map f)
        from rfl,List.append_assoc]

end Served

variable {α : Type} (Γ : Formula.Context α) (l : α → Script) (result : α → Bits)

/-- A circuit for the next event, stable under a restriction of inputs.
A completed result is framed so a subsequent component can read the tail. -/
def Plays : Prop :=
  ∀ ⦃β : Type⦄ (f : β → α) {w v : β → Bits} {b : β → Bool},
    (∀ i, Served (l (f i)) (w i) (b i) (v i)) → Word (Γ.reindex f) w →
    Word (Γ.reindex f) (fun i => report (result (f i)) (b i) (v i))

end GI.Quartic.OrdinaryRAM.Regular.Layers
