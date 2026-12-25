module

public import GIMachine.First.Atom.Recursion.Result
public import GIMachine.First.Atom.Route.Relay

@[expose] public section

/-!
# Compiling normal-piece descent

A nonempty request exposes the degree and the counted generator list.
The empty word is reserved for a stopped search. These two cases let a
local relay act on all optional jobs. Both iteration bounds are computed
from the degree and generator count of the original job.
-/

noncomputable section

namespace GI.RAM.First.Atom.Route

open Formula Image

variable {α : Type} {Γ : Context α}

theorem request_empty (x : Option Job) : (request x).length = 0 ↔ x = none := by
  cases x with
  | none => exact iff_of_true rfl rfl
  | some j => simp [request, Codec.nat_length]

theorem capacity_num (x : α → Job) (hn : Num Γ (fun a => (x a).v.n))
    (hs : PermList Γ (fun a => (x a).s.map (x a).v.act)) :
    Num Γ (fun a => capacity (some (x a))) := by
  have hm : Num Γ (fun a => (x a).s.length) := hs.count.congr (fun _ => List.length_map _)
  have hq : Num Γ (fun a => (x a).v.n ^ 2) := (hn.mul hn).congr (fun _ => (pow_two _).symm)
  have hw : Num Γ (fun a => width (x a)) :=
    (hm.iteLe hq hq hm).congr (fun _ => by rw [width, Nat.max_def])
  have h := hn.add (Num.const _ 1)
  exact h.add ((hw.add (Num.const _ 1)).add (hw.mul (h.mul h)))

variable (route : ∀ j : Job, Port j.v.n j.s.length)
  (step : ∀ {α : Type} {Γ : Context α} (x : α → Job),
    Num Γ (fun a => (x a).v.n) →
    PermList Γ (fun a => (x a).s.map (x a).v.act) →
    Relay Γ (fun a => (route (x a)).target) (fun a => response (some (x a))))

def advance : Option Job → Option Job
  | none => none
  | some j => (route j).target

theorem advance_smaller (x : Option Job) (h : rank x ≠ 0) :
    rank (advance route x) < rank x := by
  cases x with
  | none => exact False.elim (h rfl)
  | some j =>
    rw [advance]
    cases he : (route j).target with
    | none => exact Nat.zero_lt_succ _
    | some y => exact Nat.succ_lt_succ ((route j).smaller y he)

include step in
theorem dispatch (x : α → Option Job) (hx : Word Γ (fun a => request (x a))) :
    Relay Γ (fun a => advance route (x a)) (fun a => response (x a)) := by
  refine Relay.branch (bit_isZero hx.length) ?_ ?_
  · apply Relay.adjust (Relay.stop (Word.const _ []))
    · intro a
      rw [(request_empty _).mp a.property]
      rfl
    · intro a
      rw [(request_empty _).mp a.property]
      rfl
  · let e := @Subtype.val α (fun a => ¬(request (x a)).length = 0)
    have ext : ∀ a, ∃ j, x (e a) = some j := by
      intro a
      cases he : x (e a) with
      | none => exact False.elim (a.property ((request_empty _).mpr he))
      | some j => exact ⟨j,rfl⟩
    choose y hy using ext
    have h : Word (Γ.reindex e) (fun a => request (some (y a))) :=
      (hx.reindex e).congr (fun a => congrArg request (hy a))
    have hn : Num (Γ.reindex e) (fun a => (y a).v.n) :=
      h.headField.congr (fun _ => field_zero _ _)
    have hs : PermList (Γ.reindex e) (fun a => (y a).s.map (y a).v.act) :=
      (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
    exact (step y hn hs).adjust (fun a => congrArg (advance route) (hy a).symm)
      (fun a => congrArg response (hy a).symm)

include step in
def driver : Recursion.Driver (Option Job) where
  request := request
  response := response
  next := advance route
  rank := rank
  cap := capacity
  decrease := advance_smaller route
  stable x h := by cases x with
    | none => rfl
    | some j => exact False.elim (Nat.succ_ne_zero _ h)
  terminal x h := by cases x with
    | none => rfl
    | some j => exact False.elim (Nat.succ_ne_zero _ h)
  space x := by cases x with
    | none => exact le_rfl
    | some j => exact Port.capacity_le j (route j)
  smallIn := request_le
  smallOut := response_le
  down x h := (dispatch route step x h).down
  up x h := (dispatch route step x h).up

include step in
theorem machine : PieceComputer := by
  intro α Γ v inst s hs hn hg
  let x : α → Job := fun a => { v := v a, s := s a, hs := hs a }
  exact (driver route step).compute (fun a => some (x a)) (hn.put.append hg)
    (hn.add (Num.const _ 1)) (capacity_num x hn hg)

end GI.RAM.First.Atom.Route
