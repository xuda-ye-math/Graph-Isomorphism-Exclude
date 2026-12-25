module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackMotion

@[expose] public section

/-! # Use the exact inverse shift on each reached batch tail -/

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


def Motions (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ l : ∀ i, Reached (d (e i)), Visible l Δ →
    ∀ g : ∀ i, (l i).Batch, (∀ i, g i ∈ (l i).coreTails) →
      Scan.Table Δ (fun i => (l i).batchAct (g i)) →
      Scan.Table Δ (fun i => (x (e i)).fullAction ((g i).val * (l i).spanMove)) →
      Motion (fun i => s (e i)) l g Δ

theorem shifted (a : Arithmetic s Γ) (h : Motions s Γ) : Shifted s Γ := by
  intro β Δ e inc l v g mem hg offset
  exact motionRows (fun i => s (e i)) l g (Arithmetic.pull s a inc) (h inc l v g mem hg offset)

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
