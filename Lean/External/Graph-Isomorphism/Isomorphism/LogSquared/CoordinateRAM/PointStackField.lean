module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerDirect

@[expose] public section

/-! # Remove the tower chart from the remaining stack input -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead
open PointBoard PointBoard.BranchPlan
variable {x : α → PointBoard} {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, Setup (w i))


def Arithmetic (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  Num Γ (fun i => (s i).n) ∧
    Nonunit.Visible Γ (p := fun i => (x i).p) (fun i => (s i).field)

theorem Arithmetic.pull (h : Arithmetic s Γ) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Arithmetic (fun i => s (e i)) Δ := by
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  unfold Arithmetic at *
  exact ⟨h.1.weaken inc,h.2.weaken inc⟩

open GI.FiniteAlgebra.ExtensionRows
variable (l : ∀ i, Reached (d i)) (g : ∀ i, (l i).Batch)

def RowsAndCalls (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let a := fun i => Coordinates.fromBasis (tower (s i).field (s i).basis)
  let t := fun i => (s i).task (l i) (g i)
  Word Γ (fun i => Elimination.rows (a i).tests (t i).xs) ∧
    Word Γ (fun i => Elimination.rows (a i).tests (t i).ys) ∧ EqualCalls Γ t a

theorem ready (f : Arithmetic s Γ) (j : RowsAndCalls s l g Γ) : AtTail s l g Γ := by
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  let _ : ∀ i, Module (ZMod (x i).p) (u i).V :=
    fun i => Module.compHom _ (algebraMap (ZMod (x i).p) (u i).F)
  let _ : ∀ i, IsScalarTower (ZMod (x i).p) (u i).F (u i).V :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  unfold Arithmetic at f
  exact ⟨TowerReduction.direct (fun i => (s i).basis) f.2 f.1,j⟩

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
