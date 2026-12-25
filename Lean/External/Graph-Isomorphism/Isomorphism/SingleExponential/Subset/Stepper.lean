module

public import Isomorphism.SingleExponential.Subset.Kernel

@[expose] public section

/-!
# One simultaneous level of point-table bisections
-/

noncomputable section

namespace GI.RAM.SingleExponential.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset
open Formula First First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
open GI.RAM.ShortRead GI.Position.Batches

variable (t : Mode) (c : Matrix t) (k : ℕ) (I J : Axis (chart t))

def stage : Matrix t :=
  fun P Q => (bisect (ρ t) (chart t).d t.gens (pointCells c) k P Q).run t.solve

abbrev cut (x : Mode) (P : Axis (chart x)) := (chart x).d.first P (P.card / 2)
abbrev targets (x : Mode) (P Q : Axis (chart x)) := (chart x).d.targets Q (P.card / 2)

def combine (x : Mode) (u v : Cell x) := (meet u v).run x.solve

def splitAnswer (r : Matrix t) (P Q V : Axis (chart t)) :=
  combine t (r (cut t P) V) (r (P \ cut t P) (Q \ V))

def alternatives (r : Matrix t) (P Q : Axis (chart t)) :=
  GeneratorCoset.merge ((targets t P Q).map (splitAnswer t r P Q))

theorem zero : stage t c 0 I J = none := rfl

theorem advance : stage t c (k+1) I J =
    if h : I.card = J.card then
      if I.card = 0 then whole t.gens
      else if e : I.card = 1 then
        combine t (point (ρ t) t.gens (Domain.single I e) (Domain.single J (h.symm.trans e)))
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
    (one (ρ t) (chart t).d t.gens c).run t.solve =
    combine t (c ∅ ∅) (stage t c ((chart t).n+1) Finset.univ Finset.univ) := by
  rw [one,Query.run_bind]
  rfl

end GI.RAM.SingleExponential.Subset
