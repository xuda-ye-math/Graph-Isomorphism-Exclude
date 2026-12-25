module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Kernel

@[expose] public section

/-!
# One simultaneous level of point-table bisections
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)
open GI.RAM.ShortRead GI.Position.Batches
open Mixed.Local (Task)

variable (t : Task) (c : Matrix t) (k : ℕ) (I J : Axis (board t))

def stage : Matrix t :=
  fun P Q => (bisect (ρ t) (board t).d t.N.R.actual (pointCells c) k P Q).run t.N.intersection

abbrev cut (x : Task) (P : Axis (board x)) := (board x).d.first P (P.card / 2)
abbrev targets (x : Task) (P Q : Axis (board x)) := (board x).d.targets Q (P.card / 2)

def combine (x : Task) (u v : Cell x) := (meet u v).run x.N.intersection

def answer (r : Matrix t) (P Q V : Axis (board t)) :=
  combine t (r (cut t P) V) (r (P \ cut t P) (Q \ V))

def alternatives (r : Matrix t) (P Q : Axis (board t)) :=
  GeneratorCoset.merge ((targets t P Q).map (answer t r P Q))

theorem zero : stage t c 0 I J = none := rfl

theorem advance : stage t c (k+1) I J =
    if h : I.card = J.card then
      if I.card = 0 then whole t.N.R.actual
      else if e : I.card = 1 then
        combine t (point (ρ t) t.N.R.actual (Domain.single I e) (Domain.single J (h.symm.trans e)))
          (c {Domain.single I e} {Domain.single J (h.symm.trans e)})
      else alternatives t (stage t c k) I J
    else none := by
  unfold stage
  rw [bisect]
  split
  · split
    · rfl
    split
    · rfl
    simp only [GI.Tables.Subset.split,Query.run_bind,Query.visit_run,Query.run,halves]
    rfl
  rfl

theorem bottom :
    (one (ρ t) (board t).d t.N.R.actual c).run t.N.intersection =
    combine t (c ∅ ∅) (stage t c ((board t).n+1) Finset.univ Finset.univ) := by
  rw [one,Query.run_bind]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
