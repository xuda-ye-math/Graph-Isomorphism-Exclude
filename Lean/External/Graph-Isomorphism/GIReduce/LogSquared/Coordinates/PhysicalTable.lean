module

public import GIReduce.LogSquared.Coordinates.RowOrder

@[expose] public section

/-! # Reading a fourth-power table by mixed-radix rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

namespace Physical
variable (c : CoverFacts) (main : GI.CFSG)


abbrev Row := Fin (rows C c main).length

theorem row_count : (rows C c main).length = Fintype.card (joined C c main).I :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr (label C c main))

variable (x : N.VectorPair) {b : ℕ} (L : MatchTable.Local (N := N) (joined C c main) b)

def table := Ordered.input (MatchTable.input (joined C c main) x L) (order C c main)

theorem solutions : (table C c main x L).solutions =
    (MatchTable.input (joined C c main) x L).solutions :=
  Ordered.solutions _ _

theorem short (i j : Fin (table C c main x L).rows) (z : GI.GeneratorCoset N.G)
    (h : (table C c main x L).cell i j = some z) :
    z.generators.length ≤ Nat.card P * Nat.card P :=
  MatchTable.short (joined C c main) x L (order C c main i) (order C c main j) z h

theorem lookup (i : Row C c main) :
    (joined C c main).numbering (order C c main i) = label C c main i :=
  (joined C c main).numbering.apply_symm_apply _

theorem image (i j : Row C c main) (g : N.G) :
    (table C c main x L).action.toPerm g i = j ↔
    (joined C c main).labels.act (label C c main i) g⁻¹ = label C c main j := by
  let A := joined C c main
  have r : A.numbering (order C c main i) = label C c main i := lookup C c main i
  have s : A.numbering (order C c main j) = label C c main j := lookup C c main j
  change (order C c main).symm (A.numbered.labels.act (order C c main i) g⁻¹) = j ↔ _
  rw [Equiv.symm_apply_eq,← A.numbering.injective.eq_iff,
    A.relabel_eq A.numbering,r,s]

end Physical

end GI.LogSquared.Coordinates.Native
end
