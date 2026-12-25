module

public import GIReduce.Bound.Ordinary.Nonprincipal.First
public import GIReduce.Bound.Ordinary.Nonprincipal.Presentation
public import GITheory.Abelian.Types.RowsMoves

@[expose] public section

/-!
# The remaining preliminary question on an actual elementary task

A normalized request uses the faithful synchronized chart. Its
reply is clipped before the paired inverse image is computed.
For correct earlier replies the required semantic promises hold
on the actual trace, including when that trace is empty.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Tables GI.FiniteAlgebra.Transport

abbrev OrbitReply (y : q.OrbitQuestion F w) := y.Reply
abbrev OrbitService := ∀ y : q.OrbitQuestion F w, y.Reply

def orbitSubmit (y : q.OrbitQuestion F w) : Query (q.OrbitReply F w) y.Reply :=
  .ask y fun b => .done (Linked.Input.clip (q.orbitDegree F w) b)

def OrbitGood (y : q.OrbitQuestion F w) (b : y.Reply) : Prop :=
  y.Good (q.orbitInterpret F w hn) b ∧ Compact (q.orbitDegree F w) b

def orbitStage (z : q.OrbitPair F w) : Query (q.OrbitReply F w) q.leaf.frame.Clipped :=
  w.orbitStep (q.gamma F) (q.orbitBase F w) (q.orbitProjection F) (q.top F).range.subtype
    (q.top F).range.subtype_injective z.1 z.2

def orbitSecond (z : q.OrbitPair F w) : Query (q.OrbitReply F w) q.Reply :=
  ((q.orbitStage F w z).substitute (q.orbitSubmit F w)).bind fun y => .done y.data

theorem orbit_moves :
    GI.Abelian.Preliminary.Moves (q.orbitStructure F w hn).top (q.orbitStructure F w hn).product :=
  (q.orbitStructure F w hn).moves

variable (z : q.OrbitPair F w) (R : q.OrbitService F w)

theorem orbitSecond_trace :
    (q.orbitSecond F w z).requests R =
      (q.orbitStage F w z).requests (Query.induced (q.orbitSubmit F w) R) := by
  rw [orbitSecond,Query.requests_bind,Query.requests,List.append_nil,Query.requests_substitute]
  induction (q.orbitStage F w z).requests (Query.induced (q.orbitSubmit F w) R) with
  | nil => rfl
  | cons y l ih => rw [List.flatMap_cons,ih]; rfl

theorem orbitSecond_count : ((q.orbitSecond F w z).requests R).length ≤ 1 := by
  rw [q.orbitSecond_trace]
  exact w.orbitStep_count (q.gamma F) (q.orbitBase F w) (q.orbitProjection F)
    (q.top F).range.subtype (q.top F).range.subtype_injective z.1 z.2 _

theorem orbitSecond_empty (h : z.2 = none) : (q.orbitSecond F w z).requests R = [] := by
  rw [q.orbitSecond_trace,orbitStage,h]
  rfl

def OrbitSizes (y : q.OrbitQuestion F w) : Prop :=
  let n := q.orbitDegree F w
  let m := F.degree
  let b := w.orbitListBound (q.gamma F) m
  y.first.length ≤ b + (q.leaf.frame.gens.length + (m+n)*(n+m)) ∧ y.second.generators.length ≤ b

theorem orbitSecond_sizes (hz : q.OrbitShort F w z) (y : q.OrbitQuestion F w)
    (hy : y ∈ (q.orbitSecond F w z).requests R) : q.OrbitSizes F w y := by
  rw [q.orbitSecond_trace] at hy
  exact w.orbitStep_sizes (q.gamma F) (q.orbitBase F w) (q.orbitProjection F)
    (q.top F).range.subtype (q.top F).range.subtype_injective z.1 z.2
    (Query.induced (q.orbitSubmit F w) R) hz.1 hz.2 y hy

theorem orbitSecond_direct (hz : q.OrbitExact F w z) (y : q.OrbitQuestion F w)
    (hy : y ∈ (q.orbitSecond F w z).requests R) : q.OrbitDirect F w hn y := by
  rw [q.orbitSecond_trace] at hy
  exact w.orbitStep_direct (q.gamma F) (q.orbitBase F w) (q.orbitProjection F)
    (q.top F).range.subtype (q.top F).range.subtype_injective q.leaf.simple hn z.1 z.2
    (Query.induced (q.orbitSubmit F w) R) hz.1 hz.2 y hy

theorem orbitSecond_correct (hz : q.OrbitExact F w z)
    (hR : ∀ y ∈ (q.orbitSecond F w z).requests R,
      q.OrbitDirect F w hn y → q.OrbitGood F w hn y (R y)) :
    q.Good ((q.orbitSecond F w z).run R) := by
  have hg (y) (hy : y ∈ (q.orbitStage F w z).requests (Query.induced (q.orbitSubmit F w) R)) :
      y.Good (q.orbitInterpret F w hn) (Query.induced (q.orbitSubmit F w) R y) := by
    have ht := (q.orbitSecond_trace F w z R).symm ▸ hy
    obtain ⟨ha,hb⟩ := hR y ht (q.orbitSecond_direct F w hn z R hz y ht)
    change y.Good _ (Linked.Input.clip _ (R y))
    rwa [Linked.Input.clip_eq _ hb]
  rw [orbitSecond,Query.run_bind,Query.run,Query.run_substitute]
  exact w.orbitStep_correct (q.gamma F) (q.orbitBase F w) (q.orbitProjection F)
    (q.top F).range.subtype (q.top F).range.subtype_injective q.leaf.simple hn z.1 z.2
    (Query.induced (q.orbitSubmit F w) R) hz.1 hz.2 hg

end GI.Faithful.Ordinary.Elementary.Task
