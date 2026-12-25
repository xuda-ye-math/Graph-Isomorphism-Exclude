module

public import GIReduce.Abelian.Types.Schedule
public import GIReduce.Abelian.Types.Execute
public import GIReduce.Bound.Ordinary.Elementary.Reply

@[expose] public section

/-!
# A bounded principal-vector solver

The output is compressed on the old faithful permutation domain. Its
size and the call bounds hold on arbitrary reply traces. Correctness
is required only at the actual questions, including one normalized
preliminary question with full right source if needed.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

variable [DecidableEq P] {m : ℕ} (R : Numbered d m Q)
    (x y : N.V) (f : Replies N s D C) (W : Grid N s)

open GI.FiniteAlgebra.Dispatch

def compress (z : Tables.Answer N.G) : N.Clipped where
  data := ((Result.leaf (extra := 0) z rfl).shorten N.π N.points N.faithful N.full).answer
  short _ hz := (Result.leaf (extra := 0) z rfl).short N.π N.points N.faithful N.full hz

omit [(listGroup s).Normal] in
theorem compress_eq (z : Tables.Answer N.G) :
    answers (compress N z).data = answers z :=
  ((Result.leaf (extra := 0) z rfl).shorten N.π N.points N.faithful N.full).correct

def principal : Program N s D C N.Clipped :=
  (execute N s hs hn D C R x y).bind fun z => .done (compress N z)

theorem principal_trace :
    (principal N s hs hn D C R x y).requests f = (execute N s hs hn D C R x y).requests f := by
  rw [principal,Query.requests_bind,Query.requests,List.append_nil]

theorem principal_budget :
    Ticket.Budget ((principal N s hs hn D C R x y).requests f)
      (Nat.card (Labels N s) ^ 2) := by
  rw [principal_trace,count N s hs hn]
  exact execute_budget N s hs hn D C R x y f

variable (h : Before N s hs hn D C f (principal N s hs hn D C R x y))

include h in
theorem principal_ready (v : Request C.map.range)
    (hv : Ticket.preliminary v ∈ (principal N s hs hn D C R x y).requests f) :
    Ticket.Ready hs hn D C v := by
  rw [Before,principal_trace] at h
  rw [principal_trace] at hv
  exact execute_ready N s hs hn D C R x y f h v hv

include h in
theorem principal_exact
    (hr : ∀ v, Ticket.preliminary v ∈ (principal N s hs hn D C R x y).requests f →
      Ticket.Ready hs hn D C v → Ticket.Answered hs hn D C v (f (.preliminary v))) :
    answers ((principal N s hs hn D C R x y).run f).data = {g | N.action.act g x = y} := by
  rw [Before,principal_trace] at h
  simp only [principal_trace] at hr
  rw [principal,Query.run_bind,Query.run,compress_eq]
  exact execute_correct N s hs hn D C R x y f h hr

end GI.Vector.Affine.Frame.Types
