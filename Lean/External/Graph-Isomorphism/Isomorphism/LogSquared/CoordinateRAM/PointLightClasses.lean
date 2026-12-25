module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightWidths
public import Isomorphism.LogSquared.CoordinateRAM.PointLightColors

@[expose] public section

/-! # Recover every retained color class by comparison on the original board -/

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

theorem fiber_iff (j k : Fin c.node.degree) :
    c.root.board.slot k ∈ c.root.fiber j ↔
    c.a.A.color (Ordered.slot c.a.places (c.embed k)) =
      c.a.A.color (Ordered.slot c.a.places (c.embed j)) := by
  rw [c.slot,c.slot]
  exact c.node.A.mem_fiber _ _

theorem fiberRow (s : Slots Γ (fun i => (q i).embed)) (u : CutRow.SameColors Γ (fun i => (q i).a))
    (j : ∀ i, Fin (q i).node.degree) (hj : Num Γ (fun i => (j i).val)) :
    Cover.Shown Γ (fun i => (q i).root.board) (fun i => (q i).root.fiber (j i)) := by
  let n := fun i => (q i).node.degree
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have p := (s.liftFin n).image (j := Sigma.snd) (Num.finIndex Γ n)
  apply Cover.Shown.make s.count
  exact (u inc (fun z => (q z.1).embed z.2) (fun z => (q z.1).embed (j z.1)) p
    ((s.image (j := j) hj).liftFin n)).congr
      fun z => congrArg bit (propext ((q z.1).fiber_iff (j z.1) z.2).symm)

theorem fibers (s : Slots Γ (fun i => (q i).embed)) (u : CutRow.SameColors Γ (fun i => (q i).a)) :
    Archive.Records Γ id (fun i =>
      List.ofFn fun j => (q i).root.board.code ((q i).root.fiber j)) := by
  let n := fun i => (q i).node.degree
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply Archive.array (Γ := Γ) (f := id)
    (xs := fun i j => (q i).root.board.code ((q i).root.fiber j)) s.count
  exact fiberRow (q := q ∘ Sigma.fst) (s.liftFin n) (u.pull inc) Sigma.snd (Num.finIndex Γ n)

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
