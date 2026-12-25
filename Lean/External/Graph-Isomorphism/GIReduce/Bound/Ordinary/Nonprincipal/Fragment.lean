module

public import GIReduce.Bound.Ordinary.Nonprincipal.Route
public import GIReduce.Bound.Ordinary.Nonprincipal.Potential
public import GIReduce.Abelian.Preliminary.Cheap

@[expose] public section

/-!
# The recursive fragment of a nonprincipal seed

Recursive addresses are needed only for the bounded preliminary
requests of this seed. Their mass is fixed by the orbit dimensions
and their semantics are interpreted on the faithful chart. All
ordinary questions are forwarded through the supplied bridge.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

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

open GI.Tasks GI.Faithful.Ordinary.Frame

universe n i

variable {u : Internal d} {R : Ordinary.Frame u} {C : Rules}
    {𝔅 : GI.Tasks.Branch.{n,i,0}} {x : 𝔅.Node}
    (L : R.Bridge F C c) (go : 𝔅.Calls (fun z : R.Request C => z.val.Reply) x)

def OrbitFits (y : q.OrbitQuestion F w) : Prop :=
  y.first.length ≤ (q.orbitCounts F w).left ∧ y.second.generators.length ≤ (q.orbitCounts F w).right

theorem orbit_full (y : q.OrbitQuestion F w) : y.Full (q.orbitInterpret F w hn) :=
  Set.preimage_image_eq _ (q.orbitInterpret_bijective F w hn).1

abbrev OrbitPorts (𝔅 : GI.Tasks.Branch.{n,i,0}) (x : 𝔅.Node) :=
  ∀ y : q.OrbitQuestion F w, q.OrbitFits F w y →
    𝔅.Port x y.Reply (fun b => q.OrbitDirect F w hn y → q.OrbitGood F w hn y b) (q.orbitMass F w)

variable (A : q.OrbitPorts F w hn 𝔅 x)

def orbitRoutes : OrbitSolver.Routes 𝔅 x (q.OrbitCover F w) where
  mass := q.orbitMass F w
  fits := q.OrbitFits F w
  test := fun y => by unfold OrbitFits; infer_instance
  good y b := q.OrbitDirect F w hn y → q.OrbitGood F w hn y b
  port := A

theorem orbitRoutes_allowed (g : q.OrbitAnswers F w c)
    (t : OrbitTicket F c (q.OrbitCover F w))
    (ht : t ∈ (q.runNonprincipal F w hn ha hu he H T h).requests g) :
    (q.orbitRoutes F w hn A).allowed t := by
  cases t with
  | ordinary => trivial
  | preliminary y =>
    exact q.orbitCount_lists F w y (q.orbitTrace_sizes F w hn ha hu he H T h g y
      ((q.orbitTrace_mem F w hn ha hu he H T h g y).mpr ht))

theorem orbitRoutes_valid (g : q.OrbitAnswers F w c) (t : OrbitTicket F c (q.OrbitCover F w))
    (ht : (q.orbitRoutes F w hn A).valid t (g t)) : t.Good hn (g t) := by
  cases t <;> exact ht

variable (ht : T.Correct) (hp : T.Priced)
    {work calls : ℕ} (hw : (OrbitSolver.combinedWork r a).eval (Scales.mk d).F j.measure ≤ work)
    (hc : (OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure ≤ calls)

def orbitFragment (guard : Prop) :
    GI.Tasks.Branch.Fragment go q.Reply q.Good guard 0
      (Nat.clog 2 (Nat.card q.leaf.frame.V)) work calls :=
  let D := q.orbitRoutes F w hn A
  let p := q.runNonprincipal F w hn ha hu he H T h
  { body := p.substitute (D.send L go)
    visits f := D.actual L go f p
    valid f _ hf hr := by
      rw [Query.run_substitute]
      apply q.runNonprincipal_correct F w hn ha hu he H T h (D.answer L go f) ht hp
      intro t hmem
      exact q.orbitRoutes_valid F w hn A _ t (D.route_valid L go f p hf hr t hmem
        (q.orbitRoutes_allowed F w hn ha hu he H T h A _ t hmem))
    localCost f _ := by
      rw [D.route_cost]
      exact Nat.add_le_add_right ((q.runNonprincipal_priced F w hn ha hu he H T h
        (D.answer L go f) hp).1.trans hw) _
    requests f _ := (D.route_length L go f p).trans
      (Nat.add_le_add_right ((q.runNonprincipal_priced F w hn ha hu he H T h
        (D.answer L go f) hp).2.trans hc) _)
    fourth f _ := by
      refine (D.route_mass L go f p (q.orbitTrace_count F w hn ha hu he H T h
        (D.answer L go f))).trans ((q.orbitMass_fourth F w hn).trans ?_)
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right (by norm_num)
        (by positivity)) }

end GI.Faithful.Ordinary.Elementary.Task
