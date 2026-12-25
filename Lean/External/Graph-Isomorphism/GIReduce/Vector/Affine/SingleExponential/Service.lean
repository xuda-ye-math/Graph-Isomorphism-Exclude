module

public import GIReduce.Vector.Affine.SingleExponential.Chart
public import GIReduce.Vector.Affine.Entries.Service

@[expose] public section

/-!
# Local fibers with a bounded regular search and a natural-letter test

Small factors use the orbit bound twice the order cutoff. Large
factors use their natural permutation image. The surrounding induced
permutation action, the point ordering and the chart width are shared.
-/

noncomputable section

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Faithful GI.Position.Batches
open Module
open scoped GI.Auxiliary.Scalar

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed} {i : w.Index}

variable (aux : ∀ p [Fact p.Prime], GI.Auxiliary.Solver.{0,0} (ZMod p))

namespace Chart

variable (C : w.Chart i) (v t : w.system.Component i)

def viaImage : C.Reply v t where
  answer := (aux p (C.auxiliary v t)).answer.map (GeneratorCoset.project C.map.range.subtype)
  exact := by
    rw [← C.auxiliary_exact,← (aux p (C.auxiliary v t)).sound]
    cases (aux p (C.auxiliary v t)).answer with
    | none => exact (Set.image_empty _).symm
    | some z => exact z.project_correct _
  short := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hy
    have bound := card_le_degree_pow (RightAction.ofPerm C.map.range.subtype)
      (by rw [RightAction.toPerm_ofPerm]; exact C.map.range.subtype_injective)
    rw [Nat.card_fin,← sq] at bound
    rw [GeneratorCoset.project,List.length_map]
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
      (((aux p (C.auxiliary v t)).short z hz).trans bound)

end Chart

variable (w i) {a : ℕ} (aut : GI.Simple.ExceptionalAut.{0} d a)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (ht : w.order i ≤ cap d a)

def boundedReps (v : w.system.Component i) : List (w.labels.stabilizer i) := by
  letI := w.componentEq i
  let R := Tables.Bounded.representatives (w.localAction i) v (w.localGens i) (2 * cap d a)
  have hr : R.isSome := by
    apply Option.isSome_iff_ne_none.mpr
    intro h
    exact (Orbit.overflow _ _ _ h).not_ge
      ((w.local_bound i hs hn).trans (w.small_aut i aut ht))
  exact R.get hr

theorem boundedReps_eq (v : w.system.Component i) :
    letI := w.componentEq i
    Tables.Bounded.representatives (w.localAction i) v (w.localGens i) (2 * cap d a) =
      some (w.boundedReps i aut hs hn ht v) := by
  unfold boundedReps
  exact (Option.some_get _).symm

def Chart.bounded {w : x.Seed} {i : w.Index} (C : w.Chart i)
    (aut : GI.Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
    (hn : ¬ Principal N.action x.f) (ht : w.order i ≤ cap d a)
    (v t : w.system.Component i) : C.Reply v t := by
  letI := w.componentEq i
  let R := w.boundedReps i aut hs hn ht v
  exact C.project v t (Orbit.read (w.localAction i) v (w.localGens i) R t)
    (Orbit.read_exact _ _ _ _ _ (w.localGens_eq i)
      (Tables.Bounded.representatives_valid (w.boundedReps_eq i aut hs hn ht v)).2)

def singleExponentialService : Service a w i :=
  let L := w.service i aut hs hn
  { L with
    run := if h : w.order i ≤ cap d a then L.chart.bounded aut hs hn h else L.chart.viaImage aux
    requests := fun _ _ => 0
    bound := fun _ _ => Nat.zero_le _ }

theorem large_chart (large : ¬w.order i ≤ cap d a) :
    (w.service i aut hs hn).chart.n ≤ d := by
  rw [service,dite_eq_right large]
  exact (w.recognize i (w.large_order i aut (Nat.lt_of_not_ge large))).bounded

end GI.Vector.Affine.Job.Seed
