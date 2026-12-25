module

public import GIReduce.Bound.Ordinary.Nonprincipal.Promote

@[expose] public section

/-!
# Semantics and prices on the root trace

The local service used by the simulation is shared between the
cost, length, trace and validity conclusions. No assertion about a
hypothetical answer outside the executed trace is required.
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

open GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Raised.TopService

variable {u : Internal d} {R : Ordinary.Frame u} {p : Monomial} {e : ℕ} {C : Rules}
    (scope : R.Raised F p e) (permit : RulesWithin u (budget c p e) C)
    (b : q.ParentAnswers F w R C)

def ParentGood : (t : OrbitTicket R C (q.OrbitCover F w)) → t.Reply → Prop
  | .ordinary z => z.val.Good
  | .preliminary y => fun z => q.OrbitDirect F w hn y → q.OrbitGood F w hn y z

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

theorem orbitRaised_simulation :
    let A := q.orbitRaised F w hn ha hu he H T h scope permit
    let D := q.runNonprincipal F w hn ha hu he H T h
    ∃ g : q.OrbitAnswers F w c, A.run b = D.run g ∧ A.localCost b = D.localCost g ∧
      (A.requests b).length = (D.requests g).length ∧
      q.raisedTrace F w hn ha hu he H T h scope permit b =
        q.orbitTrace F w hn ha hu he H T h g ∧
      ((∀ t ∈ A.requests b, q.ParentGood F w hn t (b t)) →
        ∀ t ∈ D.requests g, t.Good hn (g t)) := by
  obtain ⟨g,hg,hw,hl,hv⟩ := (q.orbitFirst_only F w hn ha hu he H T h).simulation scope permit
    (fun u => b (.ordinary u))
  refine ⟨q.combineAnswers F w g b,?_,?_,?_,?_,?_⟩
  · simp only [orbitRaised,runNonprincipal,Query.run,Query.run_bind,Query.reindex_run,hg]
    rfl
  · simp only [orbitRaised,runNonprincipal,Query.localCost,Query.localCost_bind,
      Query.reindex_cost,Query.reindex_run,hg,hw]
    rfl
  · simp only [orbitRaised,runNonprincipal,Query.requests,Query.requests_bind,
      Query.reindex_requests,Query.reindex_run,List.length_append,List.length_map,hg,hl]
    rfl
  · rw [q.raisedTrace_eq,q.orbitTrace_eq,hg]
    rfl
  intro hb t ht
  simp only [orbitRaised,Query.requests,Query.requests_bind,Query.reindex_requests,
    Query.reindex_run,hg] at hb
  rw [q.runNonprincipal_trace] at ht
  rcases List.mem_append.mp ht with ho|hp
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ho
    exact hv (fun v hv => hb (.ordinary v) (List.mem_append_left _
      (List.mem_map.mpr ⟨v,hv,rfl⟩))) u hu
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
  exact hb (.preliminary y) (List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩))

theorem orbitRaised_correct (ht : T.Correct) (hp : T.Priced)
    (hb : ∀ t ∈ (q.orbitRaised F w hn ha hu he H T h scope permit).requests b,
      q.ParentGood F w hn t (b t)) :
    q.Good ((q.orbitRaised F w hn ha hu he H T h scope permit).run b) := by
  obtain ⟨g,hg,_,_,_,hv⟩ := q.orbitRaised_simulation F w hn ha hu he H T h scope permit b
  rw [hg]
  exact q.runNonprincipal_correct F w hn ha hu he H T h g ht hp (hv hb)

theorem orbitRaised_priced (hp : T.Priced) :
    (q.orbitRaised F w hn ha hu he H T h scope permit).localCost b ≤
      (OrbitSolver.combinedWork r a).eval (Scales.mk d).F j.measure ∧
    ((q.orbitRaised F w hn ha hu he H T h scope permit).requests b).length ≤
      (OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure := by
  obtain ⟨g,_,hw,hl,_⟩ := q.orbitRaised_simulation F w hn ha hu he H T h scope permit b
  rw [hw,hl]
  exact q.runNonprincipal_priced F w hn ha hu he H T h g hp

end GI.Faithful.Ordinary.Elementary.Task
