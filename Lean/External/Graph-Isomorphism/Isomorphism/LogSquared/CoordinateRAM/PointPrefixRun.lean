module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixData

@[expose] public section

/-! # Reduce a successful native prefix request to its static data and active cells -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

open GI.LogSquared.Positions.Mixed

variable {r : α → ℕ} [∀ i, Fintype (x i).I] {d : ∀ i, (x i).BranchPlan (r i)}
    {u : ∀ i, Stored (d i)} {l : ∀ i, Reached (d i)}
    (b : ∀ i, (l i).Hit (u i))

def PrefixInputs (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, DecidableEq (atBatch (x i).D (Reached.space (u i)) (u i).left (l i).k).Frame :=
    fun i => frameEq (x i).D
  PrefixRead.Ready (fun i => (b i).rows) (fun i => 4*r i) Γ (fun i => (l i).pairs (u i)) ∧
  PrefixRead.Cells (fun i => (b i).rows) (fun i => 4*r i) Γ (fun i => (l i).pairs (u i))
    (productService u l)

theorem runPrefix (h : Lengths Γ x) (cap : JobTape.HasRoom Γ x) (v : PrefixInputs b Γ) :
    Word Γ (fun i => Solvable.reply ((l i).pairs (u i)) (b i).result) := by
  let _ : ∀ i, DecidableEq (atBatch (x i).D (Reached.space (u i)) (u i).left (l i).k).Frame :=
    fun i => frameEq (x i).D
  apply (PrefixRead.solver (fun i => (b i).rows) (fun i => 4*r i)
    (prefixService u l h cap) v.1 v.2).congr
  intro i
  exact congrArg (Solvable.reply ((l i).pairs (u i))) (b i).result_eq.symm

end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
