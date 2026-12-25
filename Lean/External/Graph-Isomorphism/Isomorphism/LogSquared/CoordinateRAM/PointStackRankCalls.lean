module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackApply

@[expose] public section

/-! # Leave only the equal-rank solver after reading the two actions -/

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

def CompareAt (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let a := fun i => Coordinates.fromBasis (tower (s i).field (s i).basis)
  EqualCalls Γ (fun i => (s i).task (l i) (g i)) a

theorem atOffset (f : Arithmetic s Γ) (p : Seeds s Γ) (a : Acts s Γ)
    (n : Num Γ (fun i => (x i).points.length))
    (z : StackGroups.Lists Γ l)
    (o : Scan.Table Γ (fun i => (x i).fullAction ((g i).val * (l i).spanMove)))
    (k : CompareAt s l g Γ) : Motion s l g Γ := by
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  unfold Motion
  unfold Seeds at p
  exact ⟨⟨p.1,operators s a n _ z.left⟩,
    ⟨p.2,operators s a n _ z.right⟩,forward s a f _ o,k⟩

def RankCalls (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ l : ∀ i, Reached (d (e i)), Visible l Δ →
    ∀ g : ∀ i, (l i).Batch, (∀ i, g i ∈ (l i).coreTails) →
      Scan.Table Δ (fun i => (l i).batchAct (g i)) →
      Scan.Table Δ (fun i => (x (e i)).fullAction ((g i).val * (l i).spanMove)) →
      CompareAt (fun i => s (e i)) l g Δ

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
