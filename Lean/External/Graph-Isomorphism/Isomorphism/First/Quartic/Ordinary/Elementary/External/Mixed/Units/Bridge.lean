module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Rows

@[expose] public section

/-!
# Comparing the two diagonal projections in the paired algebra

The ambient inclusion is injective. Solving against its columns
recovers the given basis coordinates of the projections. A successful
comparison is then multiplied by the same columns to recover the
matrix and read the lower left entry.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

open GI.FiniteAlgebra.TwoCopies

namespace Job

variable (x : Job)

abbrev projection (k : Fin 2) : x.paired :=
  TwoCopies.coord x.ρ (spaces (ZMod x.p) x.rs x.ts) k

abbrev comparison : Option x.paired :=
  Intertwiner.compareProjections (Basis.singleton (Fin 1) (ZMod x.p))
    x.basis (x.projection 0) (x.projection 1)

abbrev cols := (Coordinates.fromBasis x.basis).tests

theorem run_eq :
    x.run = x.comparison.map (fun M => M.val 1 0) := rfl

end Job

namespace Input

variable {α : Type} {Γ : Formula.Context α} {x : α → Job} (h : Input Γ x)
include h

theorem projection (k : Fin 2) :
    Word Γ (fun i => Elimination.row (x i).cols ((x i).projection k)) :=
  Nonunit.pull (fun i => (x i).embed.toLinearMap)
    (fun i => Coordinates.fromBasis (x i).ambient) (fun i => (x i).basis)
    h.algebra.prime h.ambient.width h.paired_size h.embedded
    (fun _ => Subtype.val_injective) (fun i => (x i).projection k) (h.diagonal k)

theorem comparison : Word Γ (fun i => Elimination.result (x i).cols (x i).comparison) :=
  UnitRAM.compare h.paired (fun i => (x i).projection 0) (fun i => (x i).projection 1)
    (h.projection 0) (h.projection 1)

theorem extract (M : ∀ i, (x i).paired)
    (hm : Word Γ (fun i => Elimination.row (x i).cols (M i))) :
    Word Γ (fun i => (x i).scalar ((M i).val 1 0)) := by
  have a := Nonunit.push (fun i => (x i).embed.toLinearMap)
    (fun i => Coordinates.fromBasis (x i).ambient) (fun i => (x i).basis)
    h.algebra.prime h.ambient.width h.paired_size h.embedded M hm
  exact h.entry (fun i => (M i).val) a 1 0

end Input


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
