module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightOrbit

@[expose] public section

/-! # Recover all coefficient columns in the exact test basis order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

open GI.RAM.ShortRead GI.Position.Equalizer GI.Position.WreathAction EqualizerRAM
variable {q : α → LightCall}

open GI.FiniteAlgebra.ExtensionRows PointBoard.Correction
attribute [local instance] ground small fullTower smallTower

attribute [local instance] endModule endTower
namespace Physical
variable (h : Physical Γ q)
include h

variable (p : PermList Γ (fun i => (q i).gens.map ((q i).l.allowedAction (q i).u)))
include p

theorem test (j : ∀ i, Fin (q i).terms.length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (q i).endRow ((q i).tests (j i)).val) := by
  have d := Nonunit.basis_width (fun i => tower (q i).s.field (q i).slotBasis)
    ((h.count.mul h.count).mul h.field.size)
  exact (Elimination.row_at (cs := fun i => (q i).cols.tests) (xs := fun i => (q i).terms)
    d (h.orbit p) (i := j) hj).congr
      fun i => congrArg (q i).endRow ((q i).testAt (j i)).symm

theorem coefficient (j : ∀ i, Fin (q i).terms.length) (hj : Num Γ (fun i => (j i).val))
    (k : ∀ i, Fin (q i).rs.length) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (q i).root.row ((q i).root.coefficient (j i) (k i))) := by
  have a := h.column (fun i => ((q i).tests (j i)).val) (h.test p j hj) k hk
  exact a.congr fun i => ((q i).row_eq (((q i).tests (j i)).val.unop ((q i).base (k i)))).symm

theorem columns :
    Word ((Γ.bindFin fun i => (q i).node.m).bindFin fun z => (q z.1).node.n)
      (fun z => (q z.1.1).root.row ((q z.1.1).root.coefficient z.1.2 z.2)) := by
  let m := fun i => (q i).terms.length
  let n := fun z : Σ i, Fin (m i) => (q z.1).rs.length
  have inc : Inclusion Γ ((Γ.bindFin m).bindFin n) (Sigma.fst ∘ Sigma.fst) :=
    ⟨some ∘ some,fun _ _ => rfl⟩
  exact (h.pull inc).coefficient ((p.liftFin m).liftFin n) (fun z => z.1.2)
    ((Num.finIndex Γ m).liftFin n) Sigma.snd (Num.finIndex (Γ.bindFin m) n)

end Physical
end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
