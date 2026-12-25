module

public import Isomorphism.LogSquared.SubsetRAM.Kernel

@[expose] public section

/-!
# One simultaneous level of point-table bisections
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SubsetPlay

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset
open Formula Image Mixed.Cover GI.RAM.ShortRead GI.Position.Batches
open Mixed.Outer (Axis Data Read Full loop pass replay)

variable (t : Task) (c : Matrix t) (k : ℕ) (I J : Axis (deck t))

def stage : Matrix t :=
  fun P Q => (bisect (ρ t) (deck t).d t.gens (pointCells c) k P Q).run t.intersection

abbrev cut (x : Task) (P : Axis (deck x)) := (deck x).d.first P (P.card / 2)
abbrev targets (x : Task) (P Q : Axis (deck x)) := (deck x).d.targets Q (P.card / 2)

def combine (x : Task) (u v : Cell x) := (meet u v).run x.intersection

def answer (r : Matrix t) (P Q V : Axis (deck t)) :=
  combine t (r (cut t P) V) (r (P \ cut t P) (Q \ V))

def alternatives (r : Matrix t) (P Q : Axis (deck t)) :=
  GeneratorCoset.merge ((targets t P Q).map (answer t r P Q))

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
    (one (ρ t) (deck t).d t.gens c).run t.intersection =
    combine t (c ∅ ∅) (stage t c ((deck t).n+1) Finset.univ Finset.univ) := by
  rw [one,Query.run_bind]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SubsetPlay
