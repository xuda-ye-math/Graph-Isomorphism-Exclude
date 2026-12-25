module

public import GIMachine.First.Atom.General.Driver.Read
public import GIMachine.First.Atom.General.Driver.Bound
public import GIMachine.First.Atom.Recursion.Result

@[expose] public section

/-!
# Compiling the quotient exposure chain

A missing child uses the empty request and empty answer. Every other
request carries both visible generator lists. The recursive driver
replays the descending step from the original request to reconstruct
each parent as it returns.
-/

noncomputable section

namespace GI.RAM.First.Atom.General

open Formula Image

variable {C : Selector} (next : Task C → Option (Task C))

def Step : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Task C),
    Num Γ (fun a => (x a).q.v.n) →
    PermList Γ (fun a => (x a).q.s.map (x a).q.v.act) →
    PermList Γ (fun a => (x a).q.t.map (x a).q.v.act) →
    Num Γ (fun a => (x a).d) →
    Relay Γ (fun a => next (x a)) (fun a => response (some (x a)))

def advance : Option (Task C) → Option (Task C)
  | none => none
  | some x => next x

variable (step : Step next) (size : Smaller next) {α : Type} {Γ : Context α}

include size in
theorem decrease (x : Option (Task C)) (h : rank x ≠ 0) :
    rank (advance next x) < rank x := by
  cases x with
  | none => exact (h rfl).elim
  | some x =>
    rw [advance]
    cases he : next x with
    | none => exact Nat.zero_lt_succ _
    | some y => exact Nat.succ_lt_succ (size x y he).1

include step in
theorem dispatch (x : α → Option (Task C)) (hx : Word Γ (fun a => request (x a))) :
    Relay Γ (fun a => advance next (x a)) (fun a => response (x a)) := by
  refine Relay.branch (bit_isZero hx.length) ?_ ?_
  · apply Relay.adjust (Relay.stop (C := C) (Word.const _ []))
    · intro a
      rw [(request_empty _).mp a.property]
      rfl
    · intro a
      rw [(request_empty _).mp a.property]
      rfl
  let e := @Subtype.val α (fun a => ¬(request (x a)).length = 0)
  have obtain_task : ∀ a, ∃ j, x (e a) = some j := by
    intro a
    cases he : x (e a) with
    | none => exact (a.property ((request_empty _).mpr he)).elim
    | some j => exact ⟨j,rfl⟩
  choose y hy using obtain_task
  have h : Word (Γ.reindex e) (fun a => request (some (y a))) :=
    (hx.reindex e).congr (fun a => congrArg request (hy a))
  obtain ⟨hn,hs,ht,hd⟩ := read y h
  exact (step y hn hs ht hd).adjust (fun a => congrArg (advance next) (hy a).symm)
    (fun a => congrArg response (hy a).symm)

include step size

def driver : Recursion.Driver (Option (Task C)) where
  request := request
  response := response
  next := advance next
  rank := rank
  cap := capacity
  decrease := decrease next size
  stable x h := by cases x with
    | none => rfl
    | some j => exact (Nat.succ_ne_zero _ h).elim
  terminal x h := by cases x with
    | none => rfl
    | some j => exact (Nat.succ_ne_zero _ h).elim
  space x := by cases x with
    | none => exact le_rfl
    | some j => exact size.bound j
  smallIn := input_bound
  smallOut := output_bound
  down x h := (dispatch next step x h).down
  up x h := (dispatch next step x h).up

theorem machine (x : α → Task C) (hn : Num Γ (fun a => (x a).q.v.n))
    (hs : PermList Γ (fun a => (x a).q.s.map (x a).q.v.act))
    (ht : PermList Γ (fun a => (x a).q.t.map (x a).q.v.act))
    (hd : Num Γ (fun a => (x a).d)) :
    Scan.Table Γ (fun a => (x a).q.v.act (x a).z) :=
  (driver next step size).compute (fun a => some (x a)) (Relay.invoke x hn hs ht hd).down
    (hn.add (Num.const _ 1)) (capacity_num x hn hs ht hd)

end GI.RAM.First.Atom.General
