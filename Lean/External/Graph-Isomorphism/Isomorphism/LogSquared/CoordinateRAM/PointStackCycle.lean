module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackRegions

@[expose] public section

/-! # Compute each cyclic basis from a seed and the listed projective operators -/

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

variable (gs : ∀ i, List (x i).D.lifted.ambient) (v : ∀ i, (u i).V)

def Cycle (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let a := fun i => Coordinates.fromBasis (tower (s i).field (s i).basis)
  Word Γ (fun i => Elimination.row (a i).tests (v i)) ∧
    BlockRun.Operators (fun i => (a i).tests) gs
      (fun i z y => (Reached.space (u i)).action.act z y) Γ

set_option maxHeartbeats 600000 in
theorem span (f : Arithmetic s Γ) (h : Cycle s gs v Γ) :
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let _ : ∀ i, DecidableEq (u i).F := fun i => (s i).decidable
  Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (s i).field (s i).basis)).tests
      ((Reached.space (u i)).spanRows (s i).basis (gs i) (v i))) := by
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let _ : ∀ i, IsScalarTower (ZMod (x i).p) (u i).F (u i).V :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let _ : ∀ i, DecidableEq (u i).F := fun i => (s i).decidable
  unfold Arithmetic at f
  unfold Cycle at h
  exact BlockRun.orbit (p := fun i => (x i).p) (V := fun i => (u i).V)
    (K := fun i => (u i).F) (G := fun i => ↥(x i).D.lifted.ambient) (C := fun i => (u i).F)
    (b := fun i => (s i).field) (fun i => (s i).basis) (fun i => Reached.space (u i))
    gs f.2 f.1 h.2 v h.1

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
