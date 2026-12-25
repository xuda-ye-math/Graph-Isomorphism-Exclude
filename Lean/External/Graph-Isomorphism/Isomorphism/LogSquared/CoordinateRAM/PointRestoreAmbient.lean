module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackRender
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreColumns
public import Isomorphism.LogSquared.CoordinateRAM.PointStackApply

@[expose] public section

/-! # Derive the two action readers from the existing ambient operator procedure -/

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

open PointBoard.Correction GI.RAM.ShortRead

theorem actionReaders (a : Acts s Γ) (f : Arithmetic s Γ) :
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  BothActions (fun i => (u i).model) (fun i => (s i).basis) (fun i => (s i).field) Γ := by
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let _ : ∀ i, IsScalarTower (ZMod (x i).p) (u i).F (u i).V :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  dsimp only
  intro β Δ j inc k hk
  have op := forward (fun i => s (j i)) (Acts.pull s a inc) (Arithmetic.pull s f inc) k hk
  have full : BlockRun.Forward (p := fun i => (x (j i)).p) (fun i => (s (j i)).basis)
      (fun i => (s (j i)).field) (fun i => (Reached.space (u (j i))).action.act (k i)) Δ := by
    have eq : (fun i => (Reached.space (u (j i))).move (k i) 1) =
        (fun i => (Reached.space (u (j i))).action.act (k i)) := by
      funext i
      ext y
      simp [GI.Position.Batches.Context.move]
    rw [← eq]
    exact op
  unfold Arithmetic at f
  exact readActions (fun i => (s (j i)).basis) (f.2.weaken inc) (f.1.weaken inc) _ full

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
