module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Immediate

@[expose] public section

/-!
# Root-scoped common-top comparison

Only the comparison query itself is a local table computation.
Each restoration uses an actual recursive or terminal fragment.
Their replies are pulled back jointly to the correlated source.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

variable {b : Bool} (s : F.Stage b) (w : GeneratorCoset (u.cover.group × u.cover.group))
    {m n : ℕ}


structure Comparison (R : Frame j) (c : Rules) (m n : ℕ) where
  body : R.ShortProgram c (Answer (s.pairs w))
  valid : ∀ f, ValidShort f body →
    values (body.run f) = (s.left w).agreement (s.right w) (s.offsetAction w)
  work : ∀ f, body.localCost f ≤ m
  calls : ∀ f, (body.requests f).length ≤ n

abbrev Request (work calls : ℕ) (q : s.Ticket w) :=
  Branch.Fragment go q.Reply q.job.Good True q.frame.taskMass 0 work calls

namespace Comparison

variable {s w go} (P : Comparison s w R c m n)
    (L : ∀ q : s.Ticket w, Request go s w work calls q)
    (fee : ℕ) (f : R.ShortAnswers c)

def program : R.ShortProgram c (Stage.Job.rows (s := s) w).Reply :=
  .charge fee (P.body.bind fun z =>
    (((s.left w).restore (s.right w) fee z).substitute (fun q => (L q).body)).bind fun out =>
      .charge fee (.done ((s.left w).recover (s.right w) out)))

def attempt := (s.left w).restore (s.right w) fee (P.body.run f)

def log := (P.attempt fee f).requests (fun q => (L q).body.run f)

def visits := (P.log L fee f).flatMap (fun q => (L q).visits f)

theorem run : (P.program L fee).run f =
    (s.left w).recover (s.right w) ((P.attempt fee f).run (fun q => (L q).body.run f)) := by
  simp only [program,Query.run,Query.run_bind,Query.run_substitute]
  rfl

theorem requests : (P.program L fee).requests f =
    P.body.requests f ++ (P.log L fee f).flatMap (fun q => (L q).body.requests f) := by
  simp only [program,Query.requests,Query.requests_bind,Query.requests_substitute,List.append_nil]
  rfl

theorem length : (P.log L fee f).length ≤ 2 :=
  ((s.left w).restore_price (s.right w) _ _ _).2

theorem correct (hf : ValidShort f (P.program L fee))
    (hr : ∀ z ∈ P.visits L fee f, ValidShort f (go z) → B.Good (B.next x z) ((go z).run f)) :
    (Stage.Job.rows (s := s) w).Good ((P.program L fee).run f) := by
  unfold ValidShort at hf
  rw [P.requests] at hf
  have he := P.valid f (fun z hz => hf z (List.mem_append_left _ hz))
  rw [P.run,attempt]
  apply (s.left w).recover_exact (s.right w) (s.offsetAction w)
  rw [(s.left w).restore_exact (s.right w) _ _ _ (fun q hq =>
    (L q).valid f True.intro
      (fun z hz => hf z (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,hz⟩)))
      (fun z hz => hr z (List.mem_flatMap.mpr ⟨q,hq,hz⟩))),he]
  rfl

end Comparison

end Raised

end GI.Faithful.Ordinary.Frame
