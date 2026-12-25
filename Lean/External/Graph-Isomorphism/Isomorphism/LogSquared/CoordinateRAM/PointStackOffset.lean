module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackInput

@[expose] public section

/-! # Take the input at the actual heavy tail, in its native basis -/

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


def AtTail (l : ∀ i, Reached (d i)) (g : ∀ i, (l i).Batch) (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  Input (t := fun i => (s i).task (l i) (g i))
    (p := fun i => (x i).p) (k := fun i => (s i).e) (fun i => (s i).field) Γ

theorem readTail (l : ∀ i, Reached (d i)) (g : ∀ i, (l i).Batch) (h : AtTail s l g Γ) :
    Word Γ (fun i => Solvable.reply (l i).productAct
      ((l i).productAt (u i) (w i).solver (g i)).answer) := by
  let _ : ∀ i, Fact (x i).p.Prime := fun i => (s i).prime
  let _ : ∀ i, Algebra (ZMod (x i).p) (u i).F := fun i => (s i).algebra
  have z := read (t := fun i => (s i).task (l i) (g i))
    (p := fun i => (x i).p) (k := fun i => (s i).e) (fun i => (s i).field) h
  exact z.congr fun i => (s i).word (l i) (g i)

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
