module

public import GIReduce.Bound.Ordinary.Nonprincipal.Cost

@[expose] public section

/-!
# Nonprincipal solver with ordinary and preliminary requests

The first part uses only short requests in the original frame.
The second part can ask one normalized preliminary question in the
explicit chart. Correctness requires answers only on the executed
trace. Every preliminary request on a correct ordinary trace is
normalized.
-/

noncomputable section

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

inductive OrbitTicket (c : Rules) (G : Type) where
  | ordinary (u : F.Request c)
  | preliminary (y : GI.Abelian.Preliminary.Request G)

namespace OrbitTicket

variable {q F w}

abbrev Reply {G : Type} : OrbitTicket F c G → Type
  | .ordinary u => u.val.Reply
  | .preliminary y => y.Reply

def Good (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) :
    (t : OrbitTicket F c (q.OrbitCover F w)) → t.Reply → Prop
  | .ordinary u => u.val.Good
  | .preliminary y => fun b => q.OrbitDirect F w hn y → q.OrbitGood F w hn y b

end OrbitTicket

abbrev OrbitAnswers (c : Rules) := ∀ t : OrbitTicket F c (q.OrbitCover F w), t.Reply

variable (g : q.OrbitAnswers F w c)

def orbitOld (u : F.Request c) : u.val.Reply := g (.ordinary u)

def orbitNew (y : q.OrbitQuestion F w) : y.Reply := g (.preliminary y)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def orbitAfter :=
  (q.orbitFirst F w hn ha hu he H T h).run (q.orbitOld F w g)

def runNonprincipal : Query (OrbitTicket.Reply (F := F) (c := c) (G := q.OrbitCover F w)) q.Reply :=
  .charge ((q.orbitCounts F w).fee r.operation) <|
    (Query.reindex (Reply := OrbitTicket.Reply) OrbitTicket.ordinary
      (q.orbitFirst F w hn ha hu he H T h)).bind fun z =>
      Query.reindex (Reply := OrbitTicket.Reply) OrbitTicket.preliminary (q.orbitSecond F w z)

theorem runNonprincipal_trace :
    (q.runNonprincipal F w hn ha hu he H T h).requests g =
      ((q.orbitFirst F w hn ha hu he H T h).requests (q.orbitOld F w g)).map OrbitTicket.ordinary ++
      ((q.orbitSecond F w (q.orbitAfter F w hn ha hu he H T h g)).requests
        (q.orbitNew F w g)).map OrbitTicket.preliminary := by
  rw [runNonprincipal,Query.requests,Query.requests_bind,Query.reindex_requests,
    Query.reindex_run,Query.reindex_requests]
  rfl

theorem runNonprincipal_first (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u, OrbitTicket.ordinary u ∈ (q.runNonprincipal F w hn ha hu he H T h).requests g →
      u.val.Good (q.orbitOld F w g u)) :
    q.OrbitExact F w (q.orbitAfter F w hn ha hu he H T h g) := by
  apply q.orbitFirst_exact F w hn ha hu he H T h (q.orbitOld F w g) ht hp
  intro u hu
  apply hf
  rw [q.runNonprincipal_trace]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩)

theorem runNonprincipal_correct (ht : T.Correct) (hp : T.Priced)
    (hg : ∀ t ∈ (q.runNonprincipal F w hn ha hu he H T h).requests g, t.Good hn (g t)) :
    q.Good ((q.runNonprincipal F w hn ha hu he H T h).run g) := by
  have hz := q.runNonprincipal_first F w hn ha hu he H T h g ht hp
    (fun u h => hg (.ordinary u) h)
  rw [runNonprincipal,Query.run,Query.run_bind,Query.reindex_run,Query.reindex_run]
  apply q.orbitSecond_correct F w hn (q.orbitAfter F w hn ha hu he H T h g) (q.orbitNew F w g) hz
  intro y hy
  apply hg (.preliminary y)
  rw [q.runNonprincipal_trace]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩)

end GI.Faithful.Ordinary.Elementary.Task
