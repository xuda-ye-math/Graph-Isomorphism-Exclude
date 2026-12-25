module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankRange

@[expose] public section

/-! # Check label membership using only displayed columns and the visible action -/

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

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport
namespace Displayed
variable (h : Displayed Γ q) (g : ∀ i, HeavyProduct (q i).a.D)
include h

theorem scalar : ScalarSpace Γ (fun i => (q i).c) (fun i => (q i).tape) :=
  (TowerReduction.direct (fun i => (q i).b) h.field h.n).space

theorem images (hg : Scan.Table Γ (fun i => action (q i).a (g i))) :
    Word Γ (fun i => Elimination.rows (q i).tape.tests ((q i).moved (g i))) := by
  let l := fun i => columns (q i).left
  let k := fun i => (l i).length
  have hx := Elimination.all_rows h.scalar.width h.left
  have hy := h.move (Δ := Γ.bindFin k) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun z => g z.1) (hg.liftFin k) (fun z => (l z.1).get z.2) hx
  exact Elimination.map_rows (p := fun i => (q i).a.p) (V := fun i => (q i).V)
    (cs := fun i => (q i).tape.tests) (l := l) (fun i => (q i).operator (g i))
    (Elimination.count h.left) hy

theorem check (hg : Scan.Table Γ (fun i => action (q i).a (g i))) :
    Num Γ (fun i => bit (g i ∈ (q i).wanted)) := by
  have hs := h.scalar
  have x := hs.expand (h.images g hg)
  have y := hs.expand h.right
  exact (Elimination.equal_spans (fun i => (q i).tape) _ _ h.field.prime hs.width x y).congr
    fun i => congrArg bit (propext (primeTest (q i) (g i)))

end Displayed

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
