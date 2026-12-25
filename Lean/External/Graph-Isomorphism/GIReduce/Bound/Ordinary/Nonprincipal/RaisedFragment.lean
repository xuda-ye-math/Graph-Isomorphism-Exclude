module

public import GIReduce.Bound.Ordinary.Nonprincipal.Simulation
public import GIReduce.Bound.Ordinary.Nonprincipal.Fragment

@[expose] public section

/-!
# A nonprincipal fragment in the original scope

All short calls are already expressed in the original frame.
The recorded child list contains one preliminary task exactly when
the normalized intersection is issued.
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

open GI.Tasks

universe n i

variable {𝔅 : GI.Tasks.Branch.{n,i,0}} {x : 𝔅.Node}
    (go : 𝔅.Calls (fun z : R.Request C => z.val.Reply) x)
    (A : q.OrbitPorts F w hn 𝔅 x)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

theorem raisedTrace_count (b : q.ParentAnswers F w R C) :
    (q.raisedTrace F w hn ha hu he H T h scope permit b).length ≤ 1 := by
  obtain ⟨g,_,_,_,ht,_⟩ := q.orbitRaised_simulation F w hn ha hu he H T h scope permit b
  rw [ht]
  exact q.orbitTrace_count F w hn ha hu he H T h g

theorem raisedRoutes_allowed (b : q.ParentAnswers F w R C) (t : OrbitTicket R C (q.OrbitCover F w))
    (ht : t ∈ (q.orbitRaised F w hn ha hu he H T h scope permit).requests b) :
    (q.orbitRoutes F w hn A).allowed t := by
  cases t with
  | ordinary => trivial
  | preliminary y =>
    obtain ⟨g,_,_,_,heq,_⟩ := q.orbitRaised_simulation F w hn ha hu he H T h scope permit b
    apply q.orbitCount_lists F w y
    apply q.orbitTrace_sizes F w hn ha hu he H T h g y
    rw [← heq,raisedTrace]
    exact List.mem_filterMap.mpr ⟨_,ht,rfl⟩

omit method in
theorem raisedRoutes_valid (t : OrbitTicket R C (q.OrbitCover F w)) (z : t.Reply)
    (ht : (q.orbitRoutes F w hn A).valid t z) : q.ParentGood F w hn t z := by
  cases t <;> exact ht

variable (ht : T.Correct) (hp : T.Priced)

def orbitRaisedFragment (guard : Prop) :
    GI.Tasks.Branch.Fragment go q.Reply q.Good guard 0
      (Nat.clog 2 (Nat.card q.leaf.frame.V))
      ((OrbitSolver.combinedWork r a).eval (Scales.mk d).F j.measure)
      ((OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure) :=
  let D := q.orbitRoutes F w hn A
  let B := R.self_bridge C
  let P := q.orbitRaised F w hn ha hu he H T h scope permit
  { body := P.substitute (D.send B go)
    visits f := D.actual B go f P
    valid f _ hf hr := by
      rw [Query.run_substitute]
      apply q.orbitRaised_correct F w hn ha hu he H T h scope permit (D.answer B go f) ht hp
      intro t hmem
      exact q.raisedRoutes_valid F w hn A t _ (D.route_valid B go f P hf hr t hmem
        (q.raisedRoutes_allowed F w hn ha hu he H T h scope permit A _ t hmem))
    localCost f _ := by
      rw [D.route_cost]
      exact Nat.add_le_add_right (q.orbitRaised_priced F w hn ha hu he H T h scope permit
        (D.answer B go f) hp).1 _
    requests f _ := (D.route_length B go f P).trans
      (Nat.add_le_add_right (q.orbitRaised_priced F w hn ha hu he H T h scope permit
        (D.answer B go f) hp).2 _)
    fourth f _ := by
      refine (D.route_mass B go f P (q.raisedTrace_count F w hn ha hu he H T h scope permit
        (D.answer B go f))).trans ((q.orbitMass_fourth F w hn).trans ?_)
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right (by norm_num)
        (by positivity)) }

end GI.Faithful.Ordinary.Elementary.Task
