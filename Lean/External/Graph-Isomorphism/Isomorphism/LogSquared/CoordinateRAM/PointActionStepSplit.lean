module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepKind

@[expose] public section

/-! # Dispatch each coefficient on its underlying compression bit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape

open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape

theorem splitAt (p : ShardCells) (q : WholeCells)
    {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (a : ∀ b, Block (y b) (i b)) : ReadAt Γ y i a := by
  unfold ShardCells at p
  unfold WholeCells at q
  intro ha k hk r hr s hs
  let P := fun b => compress (y b).D (baseSlot (y b) (i b) (a b))
  have bitP := compression (layers h) (fun b => baseSlot (y b) (i b) (a b)) ha
  unfold TensorPlay.Scalar
  apply cases_word (P := P) bitP
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have f : ReadAt (Γ.reindex e) (fun b => y (e b)) (fun b => i (e b))
        (fun b => a (e b)) := by
      choose v eq using fun b : Subtype P =>
        shardOf (y (e b)) (i (e b)) (a (e b)) b.property
      rw [funext eq]
      exact p _ (h.pull e inc) (fun b => i (e b)) (hi.weaken inc) v
    unfold ReadAt TensorPlay.Scalar at f
    with_reducible_and_instances
      exact f (ha.weaken inc) (fun b => k (e b)) (hk.weaken inc)
        (fun b => r (e b)) (hr.weaken inc) (fun b => s (e b)) (hs.weaken inc)
  · let e := @Subtype.val α (fun b => ¬P b)
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have f : ReadAt (Γ.reindex e) (fun b => y (e b)) (fun b => i (e b))
        (fun b => a (e b)) := by
      choose v eq using fun b : Subtype (fun b => ¬P b) =>
        wholeOf (y (e b)) (i (e b)) (a (e b)) b.property
      rw [funext eq]
      exact q _ (h.pull e inc) (fun b => i (e b)) (hi.weaken inc) v
    unfold ReadAt TensorPlay.Scalar at f
    with_reducible_and_instances
      exact f (ha.weaken inc) (fun b => k (e b)) (hk.weaken inc)
        (fun b => r (e b)) (hr.weaken inc) (fun b => s (e b)) (hs.weaken inc)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
