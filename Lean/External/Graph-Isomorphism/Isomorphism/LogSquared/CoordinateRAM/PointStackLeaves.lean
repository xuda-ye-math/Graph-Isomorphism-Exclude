module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackOffset

@[expose] public section

/-! # Run the rank test on every shifted product request reached by the stored plan -/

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


def Calls (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ l : ∀ i, Reached (d (e i)), Visible l Δ →
    ∀ g : ∀ i, (l i).Batch, (∀ i, g i ∈ (l i).coreTails) →
      Scan.Table Δ (fun i => (l i).batchAct (g i)) →
      Scan.Table Δ (fun i => (x (e i)).fullAction ((g i).val * (l i).spanMove)) →
      AtTail (fun i => s (e i)) l g Δ

theorem leaves (h : Calls s Γ) : ReadLeaves w Γ := by
  intro β Δ e inc l v γ Θ j k g mem hg offset
  have t : Inclusion Γ Θ (e ∘ j) :=
    ⟨k.port ∘ inc.port,fun a i => (k.value (inc.port a) i).trans (inc.value a (j i))⟩
  have p := h t (fun i => l (j i)) (Visible.pull l v k) g mem hg offset
  exact readTail (fun i => s (e (j i))) (fun i => l (j i)) g p

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
