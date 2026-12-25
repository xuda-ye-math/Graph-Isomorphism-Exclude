module

public import GIReduce.Bound.Ordinary.Nonprincipal.Covered
public import GIReduce.Bound.Ordinary.Nonprincipal.Trace
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Promote

@[expose] public section

/-!
# Promoting the orbit dialogue after a top extension

The index certificate on the unexpanded query is structural. It
passes to the existing top-service interpreter. Only the proof of
simulation fills unused answers at the smaller frame.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver.Limited

open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Raised.TopService

variable {d : ℕ} {j u : Internal d} {F : Frame j} {R : Frame u}
    {p : Monomial} {e : ℕ} {c C : Rules} {α : Type} {A : F.ShortProgram c α}
    (h : Limited A) (scope : R.Raised F p e) (permit : RulesWithin u (budget c p e) C)

include h in
theorem confined : Confined A := by
  have hc := h.proof
  clear h
  induction A with
  | done => trivial
  | charge _ _ ih => exact ih hc
  | ask _ _ ih => exact ⟨hc.1.2,fun y => ih y (hc.2 y)⟩

def lift : R.ShortProgram C α := promote scope permit A h.confined

theorem simulation (f : R.ShortAnswers C) :
    ∃ g : F.ShortAnswers c,
      (h.lift scope permit).run f = A.run g ∧
      (h.lift scope permit).localCost f = A.localCost g ∧
      ((h.lift scope permit).requests f).length = (A.requests g).length ∧
      (ValidShort f (h.lift scope permit) → ValidShort g A) :=
  simulate scope permit f A h.confined

end GI.Faithful.Ordinary.OrbitSolver.Limited

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

variable (hu : U.group ≤ F.kernel) (he : F.Exact) {c : Rules} {r : Rates} {a : ℕ}
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (f : ∀ v : F.Request c, v.val.Reply)

open GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Raised.TopService

variable {u : Internal d} {R : Ordinary.Frame u} {p : Monomial} {e : ℕ} {C : Rules}
    (scope : R.Raised F p e) (permit : RulesWithin u (budget c p e) C)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def orbitRaised : Query (OrbitTicket.Reply (F := R) (c := C) (G := q.OrbitCover F w)) q.Reply :=
  .charge ((q.orbitCounts F w).fee r.operation) <|
    (Query.reindex (Reply := OrbitTicket.Reply) OrbitTicket.ordinary
      ((q.orbitFirst_only F w hn ha hu he H T h).lift scope permit)).bind fun z =>
      Query.reindex (Reply := OrbitTicket.Reply) OrbitTicket.preliminary (q.orbitSecond F w z)

abbrev ParentAnswers (R : Ordinary.Frame u) (C : Rules) :=
  ∀ t : OrbitTicket R C (q.OrbitCover F w), t.Reply

def combineAnswers (g : F.ShortAnswers c) (f : q.ParentAnswers F w R C) :
    q.OrbitAnswers F w c
  | .ordinary z => g z
  | .preliminary y => f (.preliminary y)

variable (b : q.ParentAnswers F w R C)

def raisedTrace :=
  ((q.orbitRaised F w hn ha hu he H T h scope permit).requests b).filterMap OrbitTicket.selected

theorem raisedTrace_eq :
    q.raisedTrace F w hn ha hu he H T h scope permit b =
      (q.orbitSecond F w (((q.orbitFirst_only F w hn ha hu he H T h).lift scope permit).run
        (fun u => b (.ordinary u)))).requests (fun y => b (.preliminary y)) := by
  rw [raisedTrace,orbitRaised,Query.requests,Query.requests_bind,Query.reindex_requests,
    Query.reindex_run,Query.reindex_requests,List.filterMap_append,List.filterMap_map,
    List.filterMap_map]
  simp [Function.comp_def,OrbitTicket.selected]

end GI.Faithful.Ordinary.Elementary.Task
