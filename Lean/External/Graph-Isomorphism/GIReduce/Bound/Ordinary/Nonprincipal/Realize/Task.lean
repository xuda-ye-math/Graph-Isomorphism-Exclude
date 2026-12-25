module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Layer
public import GIReduce.Bound.Ordinary.Nonprincipal.Ledger

@[expose] public section

/-!
# Complete local part of a nonprincipal elementary task

The kernel generator list is available from the top test. Its
length pays for constructing the orbit layer. The slot quota
supplies the degree bound for every local permutation action.
No additional promise on the order of the affine space is used.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables

def totalWork (r : Rates) (a : ℕ) := (Monomial.mk 0 (13*48)).plus (batchWork r a)

end GI.Faithful.Ordinary.OrbitSolver

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.FiniteAlgebra.PermutationProgram
open GI.Bound GI.Tables
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k a : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)
    (hu : U.group ≤ F.kernel) {c : Rules} {r : Rates}
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def runOrbitEntries : Query (fun u : F.Request c => u.val.Reply) (q.OrbitGrid F w) :=
  .charge (layerFee w.points.length (q.gamma F).length)
    (w.runOrbitEntries (q.gamma F) q.leaf.simple hn q.leaf.size
      (fun O => q.orbit_positions F w hn ha O hu) H T h)

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem runOrbitEntries_short (O D : q.OrbitRows F w) (z : GeneratorCoset q.leaf.frame.G)
    (he : (q.runOrbitEntries F w hn ha hu H T h).run f O D = some z) :
    z.generators.length ≤ Nat.card (Pair (j.single hd).points) * Nat.card (Pair (j.single hd).points) := by
  rw [runOrbitEntries,Query.run] at he
  exact w.runOrbitEntries_short (q.gamma F) q.leaf.simple hn q.leaf.size
    (fun O => q.orbit_positions F w hn ha O hu) H T h f O D z he

theorem runOrbitEntries_log (O D : q.OrbitRows F w) (z : GeneratorCoset q.leaf.frame.G)
    (he : (q.runOrbitEntries F w hn ha hu H T h).run f O D = some z) :
    z.generators.length ≤ Nat.log 2 (Nat.card q.leaf.frame.G) := by
  rw [runOrbitEntries,Query.run] at he
  exact w.runOrbitEntries_log (q.gamma F) q.leaf.simple hn q.leaf.size
    (fun O => q.orbit_positions F w hn ha O hu) H T h f O D z he

theorem runOrbitEntries_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (q.runOrbitEntries F w hn ha hu H T h).requests f, u.val.Good (f u)) :
    (q.orbitRows F w).Exact ((q.runOrbitEntries F w hn ha hu H T h).run f) := by
  rw [runOrbitEntries,Query.run]
  rw [runOrbitEntries,Query.requests] at hf
  exact w.runOrbitEntries_exact (q.gamma F) q.leaf.simple hn q.leaf.size
    (fun O => q.orbit_positions F w hn ha O hu) H T h f ht hp hf (q.orbitProjection F)

theorem runOrbitEntries_priced (hp : T.Priced) :
    (q.runOrbitEntries F w hn ha hu H T h).localCost f ≤
      (OrbitSolver.totalWork r a).eval (Scales.mk d).F j.measure ∧
    ((q.runOrbitEntries F w hn ha hu H T h).requests f).length ≤
      (OrbitSolver.batchCalls r a).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := w.runOrbitEntries_priced (q.gamma F) q.leaf.simple hn q.leaf.size
    (fun O => q.orbit_positions F w hn ha O hu) H T h f hp
  rw [runOrbitEntries,Query.localCost,Query.requests]
  refine ⟨?_,hc⟩
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  refine Nat.add_le_add ?_ hw
  rw [Monomial.eval,pow_zero,one_mul,pow_mul]
  exact (layerFee_bound (j.single hd).min_measure
    ((w.row_bound q.leaf.simple hn).trans q.leaf.size.dimension) (q.gamma_length F)).trans
    (Nat.pow_le_pow_left (j.single_size hd) _)

end GI.Faithful.Ordinary.Elementary.Task
