module

public import GIReduce.Abelian.Types.SparseTop
public import GIReduce.Abelian.Types.RegularAnswer
public import GIReduce.Abelian.Types.PrincipalRequest
public import GIReduce.Bound.Pass.Requests

@[expose] public section

/-!
# The four kinds of calls in a principal reduction

Comparison and denominator questions are homogeneous vector transports
on the original covers. The other calls are a checked table on the
available top and an optional normalized preliminary request.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

inductive Ticket where
  | compare (a : Labels N s) (x y : part a)
  | probe (a : Labels N s)
  | table (I : Tables.Input Q)
  | preliminary (r : Request C.map.range)

namespace Ticket

variable {N s D C}

abbrev Reply : Ticket N s D C → Type
  | .compare a _ _ => Tables.Answer (stabilizer a)
  | .probe _ => Tables.Answer (listGroup s)
  | .table _ => Tables.Answer Q
  | .preliminary r => r.Reply

variable (D C)

def Direct (r : Request C.map.range) : Prop :=
  let _ := labelType N s hs hn
  r.Normalized (chartDenote (D.denote N.action) C.map C.kernel)
    (D.top N.action) (D.kernelProduct N.action)

def Answered (r : Request C.map.range) (t : r.Reply) : Prop :=
  let _ := labelType N s hs hn
  r.Good (chartDenote (D.denote N.action) C.map C.kernel) t

variable {D C}

def Good : (i : Ticket N s D C) → i.Reply → Prop
  | .compare a x y => fun t => answers t =
      (send a) ⁻¹' {g | (localLinear a).act g x = y}
  | .probe a => fun t => answers t = (component a).left.rangeRestrict ⁻¹'
      {g | (Regular.action (component a)).act g 1 = 1}
  | .table I => fun t => answers t = I.solutions
  | .preliminary r => fun t => Direct hs hn D C r → Answered hs hn D C r t

end Ticket

abbrev Replies := ∀ i : Ticket N s D C, i.Reply

variable (f : Replies N s D C)

def localService [DecidableEq P] : Service N s hs hn :=
  fun a x y => f (.compare a x y)

def probeService (a : Labels N s) : Probe N s a :=
  fun _ _ => f (.probe a)

def preliminaryService (r : Request C.map.range) : r.Reply :=
  f (.preliminary r)

abbrev Program := Query (Ticket.Reply (N := N) (s := s) (D := D) (C := C))

def Valid {X : Type} (q : Program N s D C X) : Prop :=
  ∀ i ∈ q.requests f, Ticket.Good hs hn i (f i)

end GI.Vector.Affine.Frame.Types
