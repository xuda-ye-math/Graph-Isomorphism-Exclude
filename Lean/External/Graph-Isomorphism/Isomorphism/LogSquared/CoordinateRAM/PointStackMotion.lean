module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackCycle

@[expose] public section

/-! # Supply the two requested lists from the forward shift and cyclic actions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan GI.FiniteAlgebra.ExtensionRows
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq
variable {x : α → PointBoard} {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, Setup (w i))

variable (l : ∀ i, Reached (d i)) (g : ∀ i, (l i).Batch)

def Motion (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let a := fun i => Coordinates.fromBasis (tower (s i).field (s i).basis)
  Cycle s (fun i => leftGens (l i)) (fun i => (u i).left) Γ ∧
    Cycle s (fun i => rightGens (l i)) (fun i => (u i).right) Γ ∧
    BlockRun.Forward (fun i => (s i).basis) (fun i => (s i).field)
      (fun i => (Reached.space (u i)).move ((g i).val * (l i).spanMove) 1) Γ ∧
    EqualCalls Γ (fun i => (s i).task (l i) (g i)) a

set_option maxHeartbeats 700000 in
theorem motionRows (f : Arithmetic s Γ) (h : Motion s l g Γ) : RowsAndCalls s l g Γ := by
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let _ : ∀ i, IsScalarTower (ZMod (x i).p) (u i).F (u i).V :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let _ : ∀ i, DecidableEq (u i).F := fun i => (s i).decidable
  unfold Motion at h
  have left := span s (fun i => leftGens (l i)) (fun i => (u i).left) f h.1
  have right := span s (fun i => rightGens (l i)) (fun i => (u i).right) f h.2.1
  unfold Arithmetic at f
  have back := BlockRun.backward (p := fun i => (x i).p) (V := fun i => (u i).V)
    (K := fun i => (u i).F) (b := fun i => (s i).field)
    (fun i => (s i).basis) f.2 f.1
    (fun i => (Reached.space (u i)).move ((g i).val * (l i).spanMove) 1) h.2.2.1
    (fun i => (Reached.space (u i)).spanRows (s i).basis (rightGens (l i)) (u i).right) right
  unfold RowsAndCalls
  exact ⟨left,back,h.2.2.2⟩

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
