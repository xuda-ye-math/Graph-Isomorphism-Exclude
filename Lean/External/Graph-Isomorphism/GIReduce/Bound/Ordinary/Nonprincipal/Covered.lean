module

public import GIReduce.Bound.Ordinary.Nonprincipal.Index

@[expose] public section

/-!
# The actual orbit tableau has no larger top

The claim is structural, including continuations reached by arbitrary
replies. Narrowing the dialogue can therefore transport the proof
with every question, without testing the index during execution.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Position.Batches.Mixed

variable {d : ℕ} {j : Internal d} {F : Frame j} {c : Rules} {V W : Type}

structure Limited (p : Query (fun z : F.Request c => z.val.Reply) V) : Prop where
  proof : Only Covered p

theorem Limited.pair (p : Query (fun z : F.Request c => z.val.Reply) V)
    (k : V → Query (fun z : F.Request c => z.val.Reply) W)
    (hp : Limited p) (hk : ∀ v, Only Covered (k v)) :
    Limited (p.bind fun v => (k v).bind fun w => .done (v,w)) :=
  ⟨hp.proof.bind (fun v => (hk v).bind (fun _ => trivial))⟩

end GI.Faithful.Ordinary.OrbitSolver

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport GI.Bound GI.Faithful GI.Tables GI.Faithful.Ordinary
open GI.Position.Batches.Mixed

variable {p d a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (hs : N.action.Simple)
    (hn : ¬ Principal N.action x.f)
    {j : Internal d} {F : Ordinary.Frame j} {hd : 5 ≤ d} {c : Ordinary.Rules} {r : Rates}
    (hz : N.Bounds (j.single hd).measure) (hm : ∀ O, w.positionCount s O ≤ F.maxLog)
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

theorem orbitEntries_only (fee : ℕ) :
    OrbitSolver.Limited (.charge fee (w.runOrbitEntries s hs hn hz hm H T h)) := by
  constructor
  rw [Only]
  unfold runOrbitEntries
  refine Only.bind ?_ (fun _ => trivial)
  apply OrbitSolver.fill_only
  rintro ⟨O,D⟩
  unfold orbitPairQuery runOrbitEntry
  rw [Only]
  refine Only.bind ?_ (fun _ => trivial)
  exact OrbitSolver.solve_only (w.orbitFrame_class s hs hn O)
    (w.orbitFrame_bounds s O hs hn h.order hz)
    (w.orbitDegree s O h.order (hm O)) H T
    (w.orbitFrame_simple s O hs hn) (w.orbitJob_nonprincipal s O hs hn D)

end GI.Vector.Affine.Job.Seed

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

open GI.Position.Batches.Mixed

theorem orbitTableCall_only (u : q.OrbitGrid F w) :
    Only OrbitSolver.Covered (q.orbitTableCall F w hn he H.top T u) := by
  unfold orbitTableCall
  split
  · rename_i hv
    exact (OrbitSolver.table_only T (q.orbit_limits F w hn he u hv H.top)
      (q.top_size F he)).bind (fun _ => trivial)
  trivial

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

theorem runOrbitEntries_only :
    OrbitSolver.Limited (q.runOrbitEntries F w hn ha hu H T h) :=
  w.orbitEntries_only (F := F) (hd := hd) (q.gamma F) q.leaf.simple hn q.leaf.size
    (fun O => q.orbit_positions F w hn ha O hu) H T h _

theorem orbitFirst_only :
    OrbitSolver.Limited (q.orbitFirst F w hn ha hu he H T h) :=
  OrbitSolver.Limited.pair (q.runOrbitEntries F w hn ha hu H T h)
    (q.orbitTableCall F w hn he H.top T)
    (q.runOrbitEntries_only F w hn ha hu H T h) (q.orbitTableCall_only F w hn he H T)

end GI.Faithful.Ordinary.Elementary.Task
